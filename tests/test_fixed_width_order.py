from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import verify


class FixedWidthOrderTest(unittest.TestCase):
    def test_rejects_another_lean_premise_or_omega_carrier(self):
        port = next(p for p in verify.fixed_width_comparison_ports() if p.name == "UInt16.lt_of_le_of_lt")
        name = "OmegaProofs." + port.name
        signature = f"@{name} : ∀ {{x y z : UInt16}}, x ≤ y → y < z → x < z"
        axioms = f"'{name}' depends on axioms: [propext]"
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            (root / "lean" / f"{port.lean_file}.lean").touch()
            proofs = root / "proofs" / port.source_directory
            proofs.mkdir(parents=True)
            # Both scalar types satisfy this law. Only the unsigned source establishes this entry.
            (proofs / port.source_name).write_text(port.controls[0].original.replace(": u16", ": i16") + "}")
            weak = signature.replace("y < z", "y ≤ z")
            with patch.object(verify, "ROOT", root), patch.object(verify, "run", return_value=weak + "\n" + axioms):
                with self.assertRaisesRegex(RuntimeError, "Unexpected Lean type"):
                    verify.verify_port(port, "lean", "pinned", "omega", root)
            with patch.object(verify, "ROOT", root), patch.object(verify, "run",
                    side_effect=[signature + "\n" + axioms, "compiled"]):
                with self.assertRaisesRegex(RuntimeError, "Expected one occurrence"):
                    verify.verify_port(port, "lean", "pinned", "omega", root)
