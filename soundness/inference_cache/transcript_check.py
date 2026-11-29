"""Check how the public checker replays inference calls from the Rust journal."""

from pathlib import Path

from soundness.strengthening.grant_consistency_check import check_module, reject_in_theorem

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parent / "driver_flow"
RUNTIME = "Omega.Strengthening.Runtime."
EXACT = ("propext", "Quot.sound")
USUAL = ("propext", "Classical.choice", "Quot.sound")


def check(run):
    nesting = "Omega.DriverFlow.RootCheck.CallNesting."
    check_module(run, "CallNesting", {
        **{nesting + name: EXACT for name in
           ("from_execution", "readback", "unique", "execution_height", "compiled_forest")},
        **{nesting + name: ("propext",) for name in ("lookup_tables", "compiled_levels")},
    }, DRIVER)
    tree = RUNTIME + "RecursiveInference.InferenceCallTree."
    calls = check_module(run, "InferenceCallTree", {
        **{tree + name: EXACT for name in
           ("Valid.replaysAt", "Valid.replays", "Valid.sameReturn", "exists_tree", "replay_iff_tree")},
        **{tree + name: USUAL for name in ("oracle_returns", "Valid.ofOracle", "valid_iff_oracle")},
    }, HERE)
    reject_in_theorem(run, calls, "RequireOneExtraInferenceLevel",
                      "tree.height ≤ depth", "tree.height < depth", "replay_iff_tree")
    check_module(run, "CallAlignment", {
        RUNTIME + "CallAlignment.Aligned.height": EXACT, RUNTIME + "CallAlignment.Call.replays": EXACT,
    }, HERE)
    log = "Omega.DriverFlow.CheckCallLog."
    check_module(run, "CheckCallLog", {
        log + name: EXACT for name in
        ("record_check", "erase_check", "actual_calls", "replay_check", "Example.finite_replay")
    }, DRIVER)
    transcript = check_module(run, "CheckTranscript", {
        RUNTIME + "CheckTranscript." + name: USUAL for name in
        ("Capture.forest", "Supported.replay", "body_checked", "authorized")
    }, HERE)
    reject_in_theorem(run, transcript, "CheckTranscriptAgainstWitness",
                      "ids[e.val] middle = (true,finish)", "ids[h.val] middle = (true,finish)", "authorized")
