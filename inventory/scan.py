"""Write the theorem declarations in every module shipped by the pinned Lean."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import LEAN_COMMIT, lean_toolchain


def scan(destination, library, module_prefix):
    lean, _ = lean_toolchain()
    if library is None:
        prefix = subprocess.check_output([lean, "--print-prefix"], text=True).strip()
        library = Path(prefix) / "lib" / "lean"
    lib = library.resolve(strict=True)
    files = sorted(path.relative_to(lib) for path in lib.rglob("*.olean"))
    if module_prefix:
        prefix_parts = tuple(module_prefix.split("."))
        files = [file for file in files
                 if file.with_suffix("").parts[:len(prefix_parts)] == prefix_parts]
    if not files:
        raise RuntimeError(f"No compiled Lean modules found in {lib}")

    counts = {"exported": 0, "private": 0}
    # Each invocation releases its mapped module data when it exits.
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as scratch:
        output = Path(scratch) / "theorems.jsonl"
        with output.open("w", encoding="utf-8", newline="\n") as stream:
            for start in range(0, len(files), 128):
                batch = files[start:start + 128]
                raw = subprocess.check_output(
                    [lean, "--run", ROOT / "inventory" / "Theorems.lean", lib, *batch],
                    cwd=ROOT, encoding="utf-8",
                )
                lines = raw.splitlines()
                if len(lines) != len(batch):
                    raise RuntimeError(f"Missing module output in batch starting at {batch[0]}")
                for file, line in zip(batch, lines):
                    row = json.loads(line)
                    if row["module"] != ".".join(file.with_suffix("").parts):
                        raise RuntimeError(f"Unexpected module name for {file}: {row['module']}")
                    names = row["exported"] + row["private"]
                    if len(set(names)) != len(names):
                        raise RuntimeError(f"Ambiguous printed theorem name in {row['module']}")
                    for kind in counts:
                        counts[kind] += len(row[kind])
                    stream.write(line + "\n")
        os.replace(output, destination)
    print(f"{LEAN_COMMIT}: {len(files)} modules, {counts['exported']} exported and "
          f"{counts['private']} private theorem declarations. Inventory: {destination}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--library", type=Path, help="Compiled library root (default: pinned Lean distribution)")
    parser.add_argument("--module-prefix", help="Include this module and its descendants (for example, Mathlib)")
    args = parser.parse_args()
    scan(args.output, args.library, args.module_prefix)
