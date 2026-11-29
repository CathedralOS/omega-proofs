from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import verify


class ParallelVerificationTest(unittest.TestCase):
    def test_each_positive_source_stays_in_one_batch(self):
        def port(name, group, source):
            return verify.Port(name, "Shared", name, [], source_directory=group, source_name=source)

        rows = [port("a", "first", "common.omg"), port("b", "other", "common.omg"),
                port("c", "first", "common.omg"), port("d", "first", "second.omg")]
        batches = verify.source_batches(rows, 8)
        self.assertEqual(sorted(sorted(p.name for p in batch) for batch in batches),
                         [["a", "c"], ["b"], ["d"]])
        self.assertEqual(verify.source_batches(rows, 1), [rows])

    def test_failed_batch_prevents_artifact_checks(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            binary = root / "omega"
            binary.write_bytes(b"immutable")
            ports = [verify.Port(name, "Shared", name, []) for name in ("good", "bad")]

            def check(port, *args, **kwargs):
                if port.name == "bad":
                    raise RuntimeError("wrong proof")

            with patch.multiple(verify, ROOT=root, PORTS=ports), \
                    patch.object(verify, "lean_toolchain", return_value=("lean", "version")), \
                    patch.object(verify, "prepare_compiler", return_value=binary), \
                    patch.object(verify, "prepare_receiver", return_value=binary), \
                    patch.object(verify, "PositiveSourceChecks"), \
                    patch.object(verify, "verify_port", side_effect=check), \
                    patch.object(verify, "verify_artifact_substitutions") as substitutions:
                with self.assertRaisesRegex(RuntimeError, "wrong proof"):
                    verify.verify(jobs=2)
                substitutions.assert_not_called()
