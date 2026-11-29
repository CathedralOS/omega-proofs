"""Check how the public checker replays inference calls from the Rust journal."""

from pathlib import Path

from soundness.arena_tree.check import child_layout
from soundness.levels.check_rust import SOURCE
from soundness.strengthening.grant_consistency_check import check_module, reject_in_theorem

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parent / "driver_flow"
RUNTIME = "Omega.Strengthening.Runtime."
EXACT = ("propext", "Quot.sound")
USUAL = ("propext", "Classical.choice", "Quot.sound")


def allocation_contract(compiler):
    source = (HERE / "AllocationContract.lean.in").read_text(encoding="utf8")
    layout = dict(child_layout((compiler / SOURCE).read_text(encoding="utf8")))
    for kind in ("Pi", "Lambda", "Apply"):
        edges = ", ".join(f"({field},{binders})" for field, binders in layout[kind])
        source = source.replace(f"@@{kind.upper()}@@", f"[{edges}]")
    return source


def check(run, compiler, out):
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
    execution = RUNTIME + "RecursiveInference.AllocationExecution.Execution."
    check_module(run, "AllocationExecution", {
        execution + "agrees": EXACT, execution + "valid": USUAL, execution + "receipt": USUAL,
    }, HERE)
    (out / "AllocationContract.lean").write_text(allocation_contract(compiler), encoding="utf8")
    contract = RUNTIME + "RecursiveInference.AllocationContract."
    generated = check_module(run, "AllocationContract", {
        contract + "bound_eq": EXACT, contract + "returned_iff": EXACT,
    }, out)
    reject_in_theorem(run, generated, "AllowOverflowingVariable", "bound read limit r = CacheScope.rowBound read limit r",
                      "bound read limit r = CacheScope.rowBound read (limit+1) r", "bound_eq")
    replay = RUNTIME + "RecursiveInference.RecordedInsert."
    recorded = check_module(run, "RecordedInsert", {
        replay + name: EXACT for name in ("returned", "exact_call", "exhausted")
    }, HERE)
    reject_in_theorem(run, recorded, "KeepAllocationCursor", "some (ws[i].key,i.succ)", "some (ws[i].key,i.castSucc)", "returned")
    allocator = RUNTIME + "RecursiveInference.AllocatorRun."
    runs = check_module(run, "AllocatorRun", {
        **{allocator + name: EXACT for name in ("run_iff", "Inputs.steps", "History.execution")},
        **{allocator + name: ("propext",) for name in ("Exact.call_at", "finish_exact")},
        allocator + "History.inserted": EXACT, allocator + "Exact.rows": (), allocator + "History.receipt": USUAL,
    }, HERE)
    reject_in_theorem(run, runs, "DiscardLastHeap", "stateAt s rs rs.length", "stateAt s rs 0", "finish_exact")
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
        **{RUNTIME + "CheckTranscript." + name: USUAL for name in ("body_checked", "authorized", "Capture.changes")},
        **{RUNTIME + "CheckTranscript." + name: EXACT for name in ("Capture.forest", "Supported.replay")},
    }, HERE)
    reject_in_theorem(run, transcript, "CheckTranscriptAgainstWitness",
                      "ids[e.val] middle = (true,finish)", "ids[h.val] middle = (true,finish)", "authorized")
    external = RUNTIME + "PhysicalCheckReturn."
    endpoint = check_module(run, "PhysicalCheckReturn", {
        **{external + name: EXACT for name in ("Window.restrict_exact", "Window.insert_exact",
            "Window.scope_exact", "Window.instantiate_exact", "Window.outside", "Return.raw_output",
            "Return.unique_output", "Return.recorded_output")},
        **{external + name: ("propext",) for name in ("Window.reads", "Window.allocator_law",
            "Window.duplicate_and_absent", "Invocation.allocator_law")},
        external + "Return.checked": USUAL, external + "authorized_external": USUAL,
    }, HERE)
    reject_in_theorem(run, endpoint, "ReturnIncomingHeap", "after = r.evaluate r.exit",
                      "after = r.evaluate r.entry", "Return.unique_output")
    reject_in_theorem(run, endpoint, "ReturnIncomingBudget", "left = r.remaining",
                      "left = r.budget", "Return.unique_output")
