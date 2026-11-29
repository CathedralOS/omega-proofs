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
    scope = RUNTIME + "ScopeSession."
    check_module(run, "PhysicalScopeLookup", {scope + name: USUAL for name in
        ("physical_lookup_exact", "PhysicalReturn.activeSnapshot", "unrelated_allocation_refused")}, HERE)
    check_module(run, "PhysicalScopeJournal", {RUNTIME + "PhysicalScopeJournal." + name: USUAL for name in
        ("active_snapshot", "run_replay_tail", "run_replay", "reverse_required")}, HERE)
    readback = RUNTIME + "PhysicalScopeReadback."
    read_source = check_module(run, "PhysicalScopeReadback", {
        **{readback + name: USUAL for name in ("verified", "completed", "physical")},
        readback + "requests_scopes": ("propext",),
    }, HERE)
    reject_in_theorem(run, read_source, "DiscardObservedScopeAllocations",
                      "(RecordedScopes.calls events) = some last", "(RecordedScopes.calls events) = some []", "completed")
    check_module(run, "PhysicalScopeCompleteness", {readback + name: USUAL for name in
        ("authentic_iff", "verify_iff", "Returns.samples", "verify_exists_iff", "relabeled_samples_refused")}, HERE)
    driver = RUNTIME + "PhysicalScopeDriver."
    check_module(run, "PhysicalScopeDriver", {
        driver + "completed": USUAL, driver + "captured": ("propext",), driver + "record": ("propext",),
    }, HERE)
    arena = RUNTIME + "RecursiveInference.ArenaOperations."
    core = check_module(run, "ArenaOperations", {
        **{arena + name: () for name in ("head_reads", "insertPi_call", "replace_call", "cache_instantiate",
            "heads_table", "shift_table", "instantiate_table", "substitute_table")},
        **{arena + name: ("propext",) for name in ("leaf_reads", "allocation_table")},
    }, HERE)
    reject_in_theorem(run, core, "SwapSubstitutionOperands",
                      "a.replace b x s.1", "a.replace x b s.1", "replace_call")
    summary = RUNTIME + "RecursiveInference.ArenaSummary."
    check_module(run, "ArenaSummary", {
        summary + "Matches.closed": USUAL, summary + "prefix_bound": EXACT, summary + "Chain.keeps": EXACT,
        summary + "stale_or_missing": (), summary + "insertion_examples": (),
    }, HERE)
    allocation = RUNTIME + "RecursiveInference.ArenaAllocationLog."
    check_module(run, "ArenaAllocationLog", {allocation + name: USUAL for name in
        ("Receipt.chains", "Receipt.summary", "Receipt.covered", "Receipt.retained", "Receipt.row",
         "Receipt.allocated_at", "Receipt.allocated_read", "allocation_prefix", "occupied_slot")}, HERE)
    transform = RUNTIME + "ArenaTransforms."
    check_module(run, "ArenaTransforms", {
        **{transform + name: USUAL for name in ("physical_of_event", "event_iff_physical", "substitution_at", "lift_at",
                          "replace_from_log", "lift_from_log")},
        transform + "replay_event": ("propext",),
    }, HERE)
    comparison = RUNTIME + "ArenaComparison."
    comparator = check_module(run, "ArenaComparison", {comparison + name: USUAL for name in
        ("Child.recorded", "Evidence.callbacks", "Evidence.writes")}, HERE)
    reject_in_theorem(run, comparator, "ReverseComparisonWrites",
                      "st.2.2 last.2.2 :=", "last.2.2 st.2.2 :=", "Evidence.writes")
    transcript = check_module(run, "CheckTranscript", {
        RUNTIME + "CheckTranscript." + name: USUAL for name in
        ("body_checked", "authorized", "Capture.changes", "Capture.forest", "Supported.replay")
    }, HERE)
    reject_in_theorem(run, transcript, "CheckTranscriptAgainstWitness",
                      "ids[e.val] middle = (true,finish)", "ids[h.val] middle = (true,finish)", "authorized")
