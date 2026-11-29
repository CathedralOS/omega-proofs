"""Join the compiled driver cache history to the decoded ordinary typing judgment."""

import argparse
from pathlib import Path

from soundness.strengthening.grant_consistency_check import (
    check_module,
    module_runner,
    reject_in_theorem,
)


def check_session_cache(lean, out, module_dirs):
    run = module_runner(lean, out, module_dirs)
    namespace = "Omega.Strengthening.CacheScope.Session."
    names = (
        "same_key",
        "every_entry",
        "inferred_result",
        "miss_then_hit",
        "leaf_writer",
        "inferred_from_leaf_writes",
    )
    axioms = dict.fromkeys(
        (namespace + name for name in names),
        ("propext", "Classical.choice", "Quot.sound"),
    )
    axioms[namespace + "binding_slot_type"] = ("propext", "Quot.sound")
    axioms[namespace + "wrong_open_result"] = ("propext",)
    source = check_module(
        run,
        "SessionCache",
        axioms,
        Path(__file__).resolve().parent,
    )
    reject_in_theorem(
        run,
        source,
        "UseInputAsLeafResult",
        "TypedHandles g (signature g) locals h k",
        "TypedHandles g (signature g) locals h h",
        "leaf_writer",
    )
    reject_in_theorem(
        run,
        source,
        "IgnoreOpenScope",
        "a.key = b.key",
        "a.term = b.term",
        "miss_then_hit",
    )
    reject_in_theorem(
        run,
        source,
        "TrustUnprovedWrites",
        "writes : Writes g s limit scopes hist",
        "writes : True",
        "inferred_result",
    )

    bindings = check_module(
        run,
        "SessionBindings",
        dict.fromkeys(
            (
                namespace + name
                for name in (
                    "read_bindings_exact",
                    "observed_scope",
                    "inferred_under_stored_bindings",
                )
            ),
            ("propext", "Classical.choice", "Quot.sound"),
        ),
        Path(__file__).resolve().parent,
    )
    binders = check_module(
        run,
        "BinderWrites",
        dict.fromkeys(
            (namespace + name for name in ("binder_writer", "inferred_from_binder_writes")),
            ("propext", "Classical.choice", "Quot.sound"),
        ),
        Path(__file__).resolve().parent,
    )
    reject_in_theorem(
        run, binders, "UseBodyAsItsType",
        ".pi result (read_exact.mp da) (read_exact.mp dy)",
        ".pi result (read_exact.mp da) (read_exact.mp db)", "lambda_writer",
    )
    reject_in_theorem(
        run,
        bindings,
        "DropInitialBindings",
        "scopeContexts g base paths",
        "scopeContexts g [] paths",
        "observed_scope",
    )
    reject_in_theorem(
        run,
        bindings,
        "ReverseBindingRows",
        "(hs.map Vertex.term)",
        "(hs.reverse.map Vertex.term)",
        "read_bindings_exact",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--modules", type=Path, required=True, nargs="+")
    args = parser.parse_args()
    check_session_cache(args.lean, args.out, args.modules)
