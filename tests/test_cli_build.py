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
