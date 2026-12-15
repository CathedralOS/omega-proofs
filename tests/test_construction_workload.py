from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from soundness.synchronization import psi_compiler as compiler


class ConstructionWorkloadTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.old = self.root / "source/application/construction/main.omg"
        self.current = self.root / "bootstrap/omega/construction/main.omg"

    def test_exactly_one_regular_fixture(self):
        for main in (self.old, self.current):
            with self.subTest(main=main):
                main.parent.mkdir(parents=True)
                main.touch()
                self.assertEqual(compiler.construction_main(self.root), main)
                main.unlink()
        with self.assertRaises(RuntimeError):
            compiler.construction_main(self.root)
        self.old.touch()
        self.current.touch()
        with self.assertRaises(RuntimeError):
            compiler.construction_main(self.root)

    def test_canonical_paths_require_the_product(self):
        with patch.object(compiler, "service_profiles", return_value=["console"]), \
                patch.object(compiler, "publish_sample") as publish:
            for main in (self.old, self.current):
                with self.assertRaisesRegex(RuntimeError, "Construction requires"):
                    compiler.paired_workload(self.root, None, [], {}, self.root, main, "build")
            publish.assert_not_called()

    def test_moved_product_still_requires_reviewed_sdk(self):
        (self.root / "source/library").mkdir(parents=True)
        moved = self.root / "elsewhere/main.omg"
        with patch.object(compiler, "service_profiles", return_value=["construction-console"]), \
                patch.object(compiler, "publish_sample") as publish:
            with self.assertRaisesRegex(RuntimeError, "Construction SDK"):
                compiler.paired_workload(self.root, None, [], {}, self.root, moved, "build")
            publish.assert_not_called()
