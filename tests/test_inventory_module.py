import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from inventory import registered
from verify import Port


class InventoryModuleTest(unittest.TestCase):
    def test_generated_equation_requires_one_selected_emission(self):
        with TemporaryDirectory() as directory:
            inventory = Path(directory) / "declarations.jsonl"
            rows = [{"module": module, "exported": ["f.eq_1"], "private": []} for module in ("First", "Second")]
            inventory.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
            def check(module, copies=1):
                port = Port("f.eq_1", "Wrapper", "equation", [], inventory_module=module)
                with patch.object(registered, "PORTS", [port]):
                    return registered.report([inventory] * copies)

            result = check("Second")
            self.assertEqual(result["ports"][0]["module"], "Second")
            self.assertEqual(result["distinct_upstream_declarations"], 1)
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                check("")
            with self.assertRaisesRegex(ValueError, "no matching theorem in Missing"):
                check("Missing")
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                check("Second", copies=2)
