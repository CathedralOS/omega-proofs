import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import verify


class SourceCheckReuseTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.library = self.root / "compiler" / "source" / "library"
        self.library.mkdir(parents=True)
        self.builtin = self.library / "builtin.omg"
        self.builtin.write_text("original library")
        self.omega = self.root / "compiler" / "omega"
        self.omega.write_text("compiler")
        self.case = self.root / "proofs" / "family"
        self.case.mkdir(parents=True)
        self.source = self.case / "law.omg"
        self.source.write_text("original statement")
        self.dependency = self.case / "helper.omg"
        self.dependency.write_text("original helper")
        self.checks = verify.PositiveSourceChecks(self.omega, self.library)
        self.env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(self.library))

    def test_only_identical_successful_inputs_are_reused(self):
        def check(dependencies=("helper.omg",), env=None):
            return self.checks.check(self.omega, self.source, dependencies, env or self.env)

        with patch.object(verify, "run", side_effect=["one", "two", "three", "four",
                                                    RuntimeError("refused"), "five"]) as run:
            self.assertEqual(check(), "one")
            self.assertEqual(check(), "one")
            self.dependency.write_text("changed helper")
            self.assertEqual(check(), "two")
            self.assertEqual(check(()), "three")
            self.assertEqual(check(env=dict(self.env, OMEGA_TEST_FLAG="different")), "four")
            self.source.write_text("changed statement")
            with self.assertRaisesRegex(RuntimeError, "refused"):
                check()
            self.assertEqual(check(), "five")
            self.assertEqual(run.call_count, 6)
        uncached = verify.PositiveSourceChecks(self.omega, self.library)
        with patch.object(verify, "run", return_value="new run") as run:
            self.assertEqual(uncached.check(self.omega, self.source, ("helper.omg",), self.env), "new run")
            run.assert_called_once()
        self.builtin.write_text("changed library")
        with self.assertRaisesRegex(RuntimeError, "library changed"):
            self.checks.finish()
        self.omega.write_text("different executable")
        with self.assertRaisesRegex(RuntimeError, "executable changed"):
            check()

    def test_negative_and_lean_binding_are_checked_for_every_port(self):
        wrapper = self.root / "lean" / "Proof.lean"
        wrapper.parent.mkdir()
        wrapper.write_text("A B")
        control = verify.NegativeControl("original", "false", ("refused false",))
        def port(name):
            return verify.Port(name, "Proof", name, [control], source_directory="family", replay=False)
        calls = []
        def run(args, *, cwd=None, env=None, expected=(0,)):
            calls.append(tuple(args))
            if args[0] == "lean":
                return "\n".join(f"'OmegaProofs.{n}' does not depend on any axioms" for n in wrapper.read_text().split())
            if expected == (0,):
                return "actual positive check"
            return "refused false" if len([a for a in calls if "negative-1" in str(a[-1])]) == 1 else "different failure"

        reports = {}
        def check(name):
            out = self.root / name
            out.mkdir()
            verify.verify_port(port(name), "lean", "pinned", self.omega, out, lean_reports=reports,
                               positive_checks=self.checks)
        with patch.object(verify, "ROOT", self.root), patch.object(verify, "COMPILER", self.omega.parent), \
                patch.object(verify, "run", side_effect=run):
            check("A")
            with self.assertRaisesRegex(RuntimeError, "Unexpected negative-control diagnostic"):
                check("B")
            self.assertEqual((self.root / "A/omega-check.log").read_text(), (self.root / "B/omega-check.log").read_text())
            self.assertEqual((self.root / "B/negative-1/omega-refusal.log").read_text(), "different failure")
            self.assertEqual(self.checks.invocations, 1)
            self.assertEqual(self.checks.reused, 1)
            wrapper.write_text("A B C")
            with self.assertRaisesRegex(RuntimeError, "Unexpected Lean axiom report"):
                check("Missing")
            self.assertEqual(sum(a[0] == "lean" for a in calls), 2)
