"""Check the scope-zero cache and same-handle conversion in a newer Omega checkout."""

import argparse
from pathlib import Path

from soundness.driver_flow import reflexive_conversion
from soundness.driver_flow.mir import compile_mir
from soundness.inference_cache import scoped_store
from soundness.strengthening.grant_consistency_check import check_module, module_runner

CACHE = Path(__file__).resolve().parents[1] / "inference_cache"


def check(lean, compiler, out, modules):
    run = module_runner(lean, out, modules)
    mir = compile_mir(compiler)
    route = reflexive_conversion.check(run, compiler, mir)
    if route != "same handle":
        raise ValueError("This checkout uses the carrier-first conversion path")
    # These mathematical modules describe an insertion history. Build them
    # here so the cache proof consumes the current history theorems.
    check_module(run, "ArenaAllocationLog", {}, CACHE)
    check_module(run, "RecordedAllocation", {}, CACHE)
    scoped_store.check_current(run, compiler, mir)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--modules", type=Path, nargs="+", required=True,
                        help="Directories containing the compiled soundness proof dependencies")
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out, args.modules)
    print("Verified the scope-zero cache and same-handle conversion")
