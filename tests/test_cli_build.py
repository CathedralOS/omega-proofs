import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from soundness.synchronization import psi_compiler as compiler


class HostedWorkloadTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()

    def check_refusal(self, path, selection, reason):
        main = self.root / path
        main.parent.mkdir(parents=True, exist_ok=True)
        main.touch()
        with patch.object(compiler, "service_profiles", return_value=[selection]) as read, \
                patch.object(compiler, "publish_sample") as publish:
            with self.assertRaisesRegex(RuntimeError, reason):
                compiler.paired_workload(self.root, None, [], {}, self.root, main, "candidate")
            read.assert_called_once_with([], {}, self.root, [main], products=True)
            publish.assert_not_called()

    def test_host_review_requires_exact_files_after_a_move(self):
        current = self.root / "current"
        older = self.root / "older"
        files = {current, older}
        current.write_bytes(b"reviewed")
        older.write_bytes(b"reviewed")
        manifest = self.root / "host.sha256"
        digest = hashlib.sha256(b"reviewed").hexdigest()
        entries = f"{digest}  older\n{digest}  current\n"
        manifest.write_text(entries)
        compiler.review_host_files(self.root, manifest, files)
        older.rename(self.root / "renamed")
        current.write_bytes(b"changed")
        with self.assertRaisesRegex(RuntimeError, "changed=1 unavailable=1 first_unavailable=older"):
            compiler.review_host_files(self.root, manifest, files)
        older.symlink_to("renamed")
        current.write_bytes(b"reviewed")
        with self.assertRaisesRegex(RuntimeError, "changed=0 unavailable=1"):
            compiler.review_host_files(self.root, manifest, files)
        older.unlink()
        (self.root / "renamed").rename(older)
        for text in (entries.splitlines()[0], entries * 2, entries.replace("older", "renamed")):
            manifest.write_text(text)
            with self.assertRaises(RuntimeError):
                compiler.review_host_files(self.root, manifest, files)

    def test_construction_controls_are_bound_to_the_original_manifest(self):
        manifest = Path("PSISYNC-MANDATORY.sha256")
        snapshot = Path("regression/4829b146")
        inputs = (manifest, snapshot / "PsiSelfFetchCheck.lean", snapshot / "PsiSelfPublicationCheck.lean")
        for name in inputs:
            target = self.root / name
            target.parent.mkdir(exist_ok=True, parents=True)
            target.write_bytes((compiler.SOURCE / name).read_bytes())
        args = ("lean", {}, self.root, self.root, self.root / "wire.omg")
        with patch.object(compiler, "SOURCE", self.root), patch.object(compiler, "publication_controls") as run:
            compiler.review_construction_publication(*args)
            self.assertEqual(run.call_args.args[5], self.root / snapshot)
            for name in inputs:
                with self.subTest(input=name):
                    path = self.root / name
                    data = path.read_bytes()
                    run.reset_mock()
                    path.write_bytes(data + b"\n")
                    with self.assertRaisesRegex(RuntimeError, "Changed Construction review input"):
                        compiler.review_construction_publication(*args)
                    path.write_bytes(data)
                    run.assert_not_called()

    def test_current_publication_failure_does_not_retry_a_historical_checker(self):
        with patch.object(compiler, "publication_controls", side_effect=RuntimeError("refused")) as run:
            with self.assertRaisesRegex(RuntimeError, "refused"):
                compiler.review_self_publication("lean", {}, self.root, self.root, self.root / "wire.omg")
            self.assertEqual(run.call_count, 1)
            self.assertEqual(run.call_args.args[5], compiler.SOURCE)

    def test_reviewed_declarations_cannot_authorize_an_installation(self):
        for path in (compiler.HOSTED_MAIN, Path("moved/main.omg")):
            with self.subTest(path=path):
                self.check_refusal(path, "hosted-cli", "ProcessArguments")

    def test_changed_build_cannot_fall_back_to_another_profile(self):
        for label in ("missing-build", "build", "entry", "exit", "output", "console", "construction-console"):
            with self.subTest(label=label):
                self.check_refusal(compiler.HOSTED_MAIN, label, "Unreviewed hosted CLI")

    def test_product_name_is_never_a_service_selection(self):
        with patch.object(compiler.verify, "run", return_value="hosted-cli\n"):
            main = self.root / compiler.HOSTED_MAIN
            with self.assertRaisesRegex(RuntimeError, "selection inventory"):
                compiler.service_profiles([], {}, self.root, [main])
            self.assertEqual(compiler.service_profiles([], {}, self.root, [main], products=True), ["hosted-cli"])
