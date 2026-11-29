"""Check context-independent inference for the same input and result handles."""

from pathlib import Path

from soundness.strengthening.grant_consistency_check import (
    check_module,
    reject_in_theorem,
)

HERE = Path(__file__).resolve().parent


def check_ordinary_cache(run):
    namespace = "Omega.Strengthening.CacheScope."
    usual = ("propext", "Classical.choice", "Quot.sound")
    check_module(
        run,
        "OrdinarySynthesis",
        {
            namespace + "closed_result": ("propext", "Quot.sound"),
            namespace + "checking_can_return_open_type": ("propext",),
            namespace + "reuse_closed_handles": usual,
        },
        HERE,
    )
    graph = check_module(
        run,
        "DecodedCache",
        {
            namespace + "graph_recorded": ("Quot.sound",),
            namespace + "decoded_cache_reuse": usual,
            namespace + "reuse_after_allocation": usual,
        },
        HERE,
    )
    for name, before, after in (
        ("ShareOneFreeLocal", "h = some 0", "h = some 1"),
        ("ShareUnknownScope", "h = some 0", "h = none"),
        ("ReturnInputAsType", "n k = some (weaken T)", "n h = some (weaken T)"),
    ):
        reject_in_theorem(run, graph, name, before, after, "decoded_cache_reuse")
    reject_in_theorem(
        run,
        graph,
        "ReturnEarlierInput",
        "(k.castLE reuse.size) = some (weaken T)",
        "((h.castLE infer.size).castLE reuse.size) = some (weaken T)",
        "reuse_after_allocation",
    )
