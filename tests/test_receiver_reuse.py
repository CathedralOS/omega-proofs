from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import verify


class ReceiverReuseTest(unittest.TestCase):
    def test_one_build_serves_all_requests_and_a_relink_invalidates_the_run(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            receiver = root / "receiver"
            receiver.write_bytes(b"first build")
            ports = [SimpleNamespace(name=name, mathlib_module=None) for name in ("first", "second")]

            def substitute(out, executable):
                self.assertEqual(executable, receiver)
                replacement = root / "replacement"
                replacement.write_bytes(b"other build")
                replacement.replace(executable)

            with patch.multiple(verify, ROOT=root, PORTS=ports), \
                    patch.object(verify, "lean_toolchain", return_value=("lean", "version")), \
                    patch.object(verify, "prepare_compiler", return_value=receiver), \
                    patch.object(verify, "prepare_receiver", return_value=receiver) as build, \
                    patch.object(verify, "PositiveSourceChecks") as checks, \
                    patch.object(verify, "verify_port") as port_check, \
                    patch.object(verify, "verify_artifact_substitutions", side_effect=substitute):
                with self.assertRaisesRegex(RuntimeError, "receiver changed during verification"):
                    verify.verify()
                build.assert_called_once_with()
                self.assertEqual([(call.args[0], call.args[-1]) for call in port_check.call_args_list],
                                 [(port, receiver) for port in ports])
                checks.return_value.finish.assert_not_called()
