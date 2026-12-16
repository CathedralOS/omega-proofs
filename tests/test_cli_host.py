import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from soundness.synchronization import psi_cli_host as host, psi_cli_packages as packages, psi_compiler as compiler


class HostInventoryTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.sdk = self.root / "external"
        self.sdk.mkdir()
        self.path = self.root / "source" / "application" / "main.omg"
        self.path.parent.mkdir(parents=True)
        self.path.write_bytes(b"edited")
        (self.sdk / "build.omg").write_bytes(b"original")
        original = hashlib.sha256(b"original").hexdigest()
        self.current = hashlib.sha256(b"edited").hexdigest()
        self.base = [f"{original}  source/application/main.omg",
                     f"{original}  source/library/other.omg"]
        self.rows = [f"1\tpublication\t{self.current}\tsource/application/main.omg",
                     f"2\tmoved\t{original}\tsource/library/build.omg"]

    def check(self):
        with patch.object(host, "pinned", side_effect=[self.base, self.rows]):
            return host.review(self.root, self.sdk)

    def test_shipped_crosswalk(self):
        base = host.pinned("PSISYNC-MANDATORY.sha256", host.BASELINE)
        rows = host.entries(base, host.pinned("PSISYNC-CLI-HOST.tsv", host.INVENTORY))
        self.assertEqual(len(base), 210)
        self.assertEqual(sum(group != "support" for group, _ in rows.values()), 210)
        with patch.object(host, "SOURCE", self.root):
            for name, expected in (("PSISYNC-MANDATORY.sha256", host.BASELINE),
                                   ("PSISYNC-CLI-HOST.tsv", host.INVENTORY)):
                (self.root / name).write_text("changed")
                with self.assertRaisesRegex(RuntimeError, "Changed hosted CLI inventory"):
                    host.pinned(name, expected)

    def test_exact_order_group_and_path(self):
        a, b = self.rows
        for rows in ([a], [b, a], [a, a], [a, b, a], [a.replace("publication", "same"), b],
                     [a, b.replace("moved", "publication")], [a, b.replace("moved", "same")],
                     [a.replace("source/", "../"), b], [a.replace("source/", "source/../"), b],
                     [a.replace("source/", "/source/"), b], [a.replace("1\t", "+\t"), b],
                     [a, b, f"+\tsupport\t{self.current}\tsource/application/main.omg"]):
            with self.subTest(rows=rows), self.assertRaises(RuntimeError):
                host.entries(self.base, rows)

    def test_bound_sdk_and_missing_source(self):
        self.assertEqual(self.check(), {"publication": 1, "moved": 1})
        (self.sdk / "build.omg").write_bytes(b"drift")
        self.path.unlink()
        with self.assertRaisesRegex(RuntimeError, "changed=1 unavailable=1"):
            self.check()

    def test_rejects_both_file_and_parent_aliases(self):
        real = self.path.rename(self.root / "original")
        self.path.symlink_to(real)
        with self.assertRaisesRegex(RuntimeError, "unavailable=1"):
            self.check()
        self.path.unlink()
        real.rename(self.path)
        directory = self.path.parent.rename(self.root / "renamed")
        self.path.parent.symlink_to(directory, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "unavailable=1"):
            self.check()

    def test_support_cannot_be_skipped_or_used_as_predecessor(self):
        extra = f"+\tsupport\t{self.current}\tsource/extra.omg"
        with self.assertRaises(RuntimeError):
            host.entries(self.base, [self.rows[0], extra])
        self.rows.append(extra)
        with self.assertRaisesRegex(RuntimeError, "source/extra.omg"):
            self.check()

    def output(self):
        rows = host.pinned("PSISYNC-CLI-HOST.tsv", host.INVENTORY)
        controls = host.CODEC | host.CODEGEN | host.REFERENCES
        return [f"{i}\t{rows[i-1].split()[-1]}\t{n}" for i, n in controls.items()]

    def test_complete_output_controls(self):
        lines = self.output()
        self.assertEqual((len(host.CODEC), len(host.CODEGEN), len(host.REFERENCES)), (7, 11, 13))
        self.assertEqual(len(lines), 31)
        with patch("builtins.print"):
            host.check_output("\n".join(lines) + "\n")
        for wrong in ([], lines[::-1], lines + lines[:1],
                      [lines[0].replace("source/", "other/"), *lines[1:]]):
            with self.assertRaisesRegex(RuntimeError, "Incomplete hosted CLI output"):
                host.check_output("\n".join(wrong))
        for idx, line in enumerate(lines):
            for changes in ([], [line.rsplit("\t", 1)[0] + "\t0"]):
                with self.subTest(idx=idx, changes=changes), self.assertRaises(RuntimeError):
                    host.check_output("\n".join(lines[:idx] + changes + lines[idx+1:]))

    def test_output_labels_cannot_replace_review(self):
        lines = self.output()
        rows = host.pinned("PSISYNC-CLI-HOST.tsv", host.INVENTORY)
        for i in host.CODEC.keys() | host.CODEGEN.keys():
            changed = rows.copy()
            fields = changed[i-1].split("\t")
            fields[1] = "publication"
            changed[i-1] = "\t".join(fields)
            with self.subTest(i=i), patch.object(host, "pinned", return_value=changed):
                with self.assertRaisesRegex(RuntimeError, "review set"):
                    host.check_output("\n".join(lines))

    def test_never_authorizes(self):
        with patch("builtins.print"):
            for scope in host.OPEN:
                with self.subTest(scope=scope), self.assertRaisesRegex(RuntimeError, "review incomplete"):
                    host.finish(host.Counter({scope: 1}), "")
            rows = host.pinned("PSISYNC-CLI-HOST.tsv", host.INVENTORY)
            counts = host.Counter(r.split("\t")[1] for r in rows)
            with self.assertRaisesRegex(RuntimeError, "Incomplete hosted CLI output"):
                host.finish(counts, "")
            with self.assertRaisesRegex(RuntimeError, "installed-provider evidence"):
                host.finish(counts, "\n".join(self.output()))

    def test_publication_requires_an_independent_canonical_pin(self):
        pair = [str(self.path), str(self.sdk / "build.omg")]
        for args in ([], pair, pair + [""], pair + ["a" * 63], pair + ["00 " * 32],
                     pair + ["A" * 64], pair + ["a" * 64, "extra"]):
            with self.subTest(args=args), self.assertRaisesRegex(ValueError, "APPROVED_BLAKE3"):
                compiler.check_dispatch(None, None, ["--cli-publication", *args])

    def test_publication_inventory_cannot_issue_a_launch(self):
        image, lock = self.path, self.sdk / "build.omg"
        pin = bytes(range(32))
        with patch.object(compiler.psi_extension, "checked_host") as stage, \
                patch.object(compiler.verify, "run", return_value="installation=unverified") as run, \
                patch.object(compiler, "paired_workload") as launch, patch("builtins.print"):
            stage.return_value.__enter__.return_value = (self.root, {}, None)
            result = compiler.check_dispatch("lean", None, [
                "--cli-publication", str(image), str(lock), pin.hex()])
            self.assertIsNone(result)
            launch.assert_not_called()
            self.assertEqual(run.call_count, 1)
            entry, sent, selected, approved = run.call_args.args[0][-4:]
            self.assertEqual((entry, sent, selected), ("PsiCliProductCheck.lean", image, lock))
            self.assertEqual(approved.read_bytes(), pin)
            run.side_effect = RuntimeError("Unreviewed publication")
            with self.assertRaisesRegex(RuntimeError, "Unreviewed publication"):
                compiler.check_dispatch("lean", None, [
                    "--cli-publication", str(image), str(lock), pin.hex()])
            launch.assert_not_called()

    def test_registered_theorems_follow_their_imports(self):
        for modules in (compiler.TARGETS, compiler.HOST_MODULES):
            seen = set()
            for name in modules:
                for line in (compiler.SOURCE / f"{name}.lean").read_text().splitlines():
                    if line.startswith("import ") and line[7:] in modules:
                        self.assertIn(line[7:], seen, name)
                seen.add(name)


class HostPackageTest(unittest.TestCase):
    source = """use {omega}/build/dependency.omg;
    use engine_test.omg as etest;
    machine build( builder: @mutable BuildPlan ) {
        builder.product = BuildProduct::Package { name: "example" };
        _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../shared" }));
        _ = builder.tests.group::<|etest|::Tests::run>();
    }
    """

    def test_only_test_group_registration_can_refer_to_test_import(self):
        with patch.object(packages, "PACKAGES", {"example": (1, 1)}):
            name, dependencies, tests = packages.parse(self.source)
            self.assertEqual((name, dependencies, list(tests)), ("example", {"../shared"}, ["engine_test.omg"]))
            for before, after in (("::run>()", "::run>(); |etest|::Tests::run()"),
                                  ("builder.tests.group", "Build::select_provider"),
                                  ("../shared", "/shared"),
                                  ("etest|", "different|"),
                                  ("engine_test.omg", "engine.omg"),
                                  ("::Tests::run", "::Tests::launch"),
                                  ("example", "other")):
                with self.subTest(before=before), self.assertRaises(RuntimeError):
                    packages.parse(self.source.replace(before, after))

    def test_fixture_needs_corresponding_test_group(self):
        with TemporaryDirectory() as tmp, patch.object(packages, "PACKAGES", {"example": (1, 1)}):
            root = Path(tmp)
            package = root / "source/application"
            package.mkdir(parents=True)
            (package / "build.omg").write_text(self.source)
            inputs = {"source/application/build.omg": ("package", ""),
                      "source/application/other_test.omg": ("fixture", "")}
            with self.assertRaisesRegex(RuntimeError, "Incomplete host package"):
                packages.review(root, inputs)
