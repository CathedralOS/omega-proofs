"""Prove ordinary physical readback and replay actual generational handles in Lean."""

import argparse
from pathlib import Path

from soundness.inference_cache import transcript_check
from soundness.arena_tree import named_check_grant, scheduler_trace, scope_observer
from soundness.driver_flow import arena_cache_access
from soundness.arena_tree.check import run_public
from soundness.driver_flow import (
    application_map,
    beta_readback,
    check_formed,
    check_formed_mutations,
    binder_program,
    leaf_cache,
    shared_cache,
    variable_write,
    paired_routes,
    public_entries,
    reflexive_conversion,
    signature_check,
    sort_calls,
)
from soundness.driver_flow.mir import Graph, compile_mir, driver_body
from soundness.driver_flow.schedule import Schedule
from soundness.ground.declarations import KERNEL
from soundness.strengthening.grant_consistency_check import (
    check_module,
    module_runner,
    reject_in_theorem,
)

HERE = Path(__file__).resolve().parent
CACHE = HERE.parent / "inference_cache"
CASES = {
    "inferenceTree": tuple("TREE_" + field for field in ("U0", "U1", "S", "A", "F", "PI", "VAR", "APP", "LAMBDA", "RESULT", "WRONG", "CARRIER", "CARRIER_TYPE", "PI_RESULT", "BAD_APPLY")),
    "leafcache": ("LEAF_SORT","SECOND_SORT","LEAF_SUCCESSOR","SEPARATE_SUCCESSOR","LEAF_ALIAS","LEAF_BODY"),
    "picompare": tuple("PI_" + name for name in ("SMALL", "LARGE", "TOP", "INNER", "OUTER", "ID", "REDEX", "LEFT_INNER", "BETA_INNER", "LEFT", "BETA", "OTHER_BINDER", "OTHER_DOMAIN")),
    "binders": tuple("BINDER_" + name for name in ("OUTER", "ANNOTATION", "SMALL", "LARGE", "X", "Y", "SMALL_HEAD", "LARGE_HEAD", "PI", "FORMATION", "BODY", "LAMBDA", "LAMBDA_TYPE", "BODY_TYPE", "BAD_PI")),
    "inference": ("WITNESS", "RESULT", "APPLY"),
    "reused": ("PARENT", "STALE", "LOCAL"),
    "application": ("OPEN_APPLICATION", "OPEN_RESULT"),
    "varbefore": ("VAR_OLDEST", "VAR_STORED", "VAR_YOUNGEST", "VAR_QUERY", "VAR_LAMBDA"),
    "varafter": ("VAR_RESULT", "VAR_PARENT_RESULT", "VAR_DOMAIN_TYPE"),
    "betabefore": ("BETA_BODY", "BETA_ARG", "BETA_PARENT"),
    "betaafter": ("BETA_RESULT",),
    "opencompare": ("OPEN_SHARED", "OPEN_SEPARATE", "OPEN_DIFFERENT"),
    "rootcheck": ("ROOT_INFERRED", "ROOT_GOAL", "ROOT_OTHER"),
    "dangling": ("DANGLING",),
    "names": ("ALIAS", "GOAL"),
    "exposure": (
        "SORT_SUBJECT", "SORT_INFERRED", "SORT_HEAD", "SORT_BETA", "SORT_LAMBDA",
        "SORT_ARGUMENT", "SORT_DOMAIN", "SORT_BODY", "SORT_REQUESTED",
    ),
}


def fixture(output):
    physical_decls = {"names": [], "exposure": [], "leafcache": [], "binders": [], "inferenceTree": []}
    level = None
    budgets = None
    grants = None
    leaves = None
    prefix = None
    rows = {}
    roots = {}
    current = None
    for line in output.splitlines():
        if not line.startswith("physical "):
            continue
        tag, *args = line.split()[1:]
        if tag == "case":
            (current,) = args
            if current not in CASES or current in rows:
                raise ValueError(line)
            rows[current] = []
            continue
        if current is None or current in roots:
            raise ValueError(line)

        def numbers(fields):
            values = [int(field) for field in fields]
            if any(i < 0 or i >= 2**32 for i in values):
                raise ValueError(fields)
            return values

        def key(fields):
            slot, generation = numbers(fields)
            return f"⟨{slot},{generation}⟩"

        if tag == "roots" and len(args) == 2 * len(CASES[current]):
            roots[current] = [key(args[i : i + 2]) for i in range(0, len(args), 2)]
        elif tag == "leaves" and current == "names" and leaves is None and len(args) == 6:
            leaves = [key(args[i : i + 2]) for i in range(0, 6, 2)]
        elif tag == "prefix" and current == "names" and prefix is None and len(args) == 8:
            prefix = [key(args[i : i + 2]) for i in range(0, 8, 2)]
        elif tag == "grants" and current == "names" and grants is None:
            grants = numbers(args)
        elif tag == "level" and current == "exposure" and level is None:
            (level,) = numbers(args)
        elif tag == "budget" and current == "exposure" and budgets is None and len(args) == 3:
            budgets = numbers(args)
        elif tag == "declaration" and current in physical_decls:
            kind, arity = numbers(args[:2])
            if kind not in (0, 1):
                raise ValueError(line)
            body = "none" if args[4:] == ["-"] else "some " + key(args[4:])
            physical_decls[current].append(
                f"⟨{str(bool(kind)).lower()},{arity},{key(args[2:4])},{body}⟩"
            )
        elif tag == "row" and len(args) >= 4:
            handle, op, payload = key(args[:2]), args[2], args[3:]
            if op in {"var", "const", "univ"} and len(payload) == 1:
                name = {"var": "variable", "const": "constant", "univ": "sort"}[op]
                code = f".{name} {numbers(payload)[0]}"
            elif op in {"pi", "lam", "app"} and len(payload) == 4:
                name = {"pi": "pi", "lam": "lambda", "app": "apply"}[op]
                code = f".{name} {key(payload[:2])} {key(payload[2:])}"
            else:
                raise ValueError(line)
            rows[current].append(f"({handle},{code})")
        else:
            raise ValueError(line)
    if roots.keys() != CASES.keys() or any(not values for values in rows.values()):
        raise ValueError("Missing physical arena case or root")
    if grants is None:
        raise ValueError("Missing compiled assumption report")
    if prefix is None or leaves is None:
        raise ValueError("Missing declaration type and body inference results")
    if level is None or budgets is None or not all(physical_decls.values()):
        raise ValueError("Missing sort result or declaration rows")
    declarations = [
        f"private def {name} : Rows := [{','.join(values)}]"
        for name, values in rows.items()
    ]
    src = (
        (HERE / "RuntimeExample.lean.in")
        .read_text(encoding="utf8")
        .replace("@@BINDER_PROOF@@", (HERE / "BinderWriteExample.lean.in").read_text(encoding="utf8"))
        .replace("@@BINDER_EXECUTION@@", (HERE / "BinderExecutionExample.lean.in").read_text(encoding="utf8"))
        .replace("@@RECURSIVE_BINDER@@", (HERE / "RecursiveBinderExample.lean.in").read_text(encoding="utf8"))
        .replace("@@PI_PROOF@@", (HERE / "RuntimePiExample.lean.in").read_text(encoding="utf8"))
        .replace("@@SORT_PROOF@@", (HERE / "RuntimeSortExample.lean.in").read_text(encoding="utf8"))
        .replace("@@INFERENCE_TREE@@", (HERE / "InferenceTreeExample.lean.in").read_text(encoding="utf8"))
        .replace("@@RECURSIVE_CACHE@@", (HERE / "RecursiveCacheExample.lean.in").read_text(encoding="utf8"))
        .replace("@@CHECK_SESSION@@", (HERE / "CheckSessionExample.lean.in").read_text(encoding="utf8"))
        .replace("@@INDEPENDENT_CACHE@@", (HERE / "IndependentCacheExample.lean.in").read_text(encoding="utf8"))
        .replace("@@SCOPED_CACHE@@", (HERE / "ScopedCacheExample.lean.in").read_text(encoding="utf8"))
        .replace("@@COMPARISON_CACHE@@", (HERE / "ComparisonCacheExample.lean.in").read_text(encoding="utf8"))
        .replace("@@SHARED_CACHE@@", (HERE / "SharedCacheExample.lean.in").read_text(encoding="utf8"))
        .replace("@@CACHE_EXECUTION@@", (HERE / "CacheExecutionExample.lean.in").read_text(encoding="utf8"))
        .replace("@@LEAF_CACHE_PROOF@@", (HERE / "LeafCacheExample.lean.in").read_text(encoding="utf8"))
        .replace("@@SIGNATURE_PROOF@@", (HERE / "SignatureExample.lean.in").read_text(encoding="utf8"))
        .replace("@@ROWS@@", "\n".join(declarations))
        .replace("@@GRANTS@@", str(grants))
    )
    for label, value in zip(("SUCCESSOR", "FREE", "MAX_SORT"), leaves, strict=True):
        src = src.replace("@@" + label + "@@", value)
    for label, value in zip(("PAIR_BUDGET", "LEFT_REMAIN", "RIGHT_REMAIN"), budgets, strict=True):
        src = src.replace("@@" + label + "@@", str(value))
    for name, labels in CASES.items():
        for label, value in zip(labels, roots[name], strict=True):
            src = src.replace("@@" + label + "@@", value)
    for label, value in zip(("TYPE", "BODY", "TYPE_RESULT", "BODY_RESULT"), prefix, strict=True):
        src = src.replace("@@PREFIX_" + label + "@@", value)
    return (
        src.replace("@@DECLS@@", "[" + ",".join(physical_decls["names"]) + "]")
        .replace("@@TREE_DECLS@@", "[" + ",".join(physical_decls["inferenceTree"]) + "]")
        .replace("@@LEAF_DECLS@@", "[" + ",".join(physical_decls["leafcache"]) + "]")
        .replace("@@BINDER_DECLS@@", "[" + ",".join(physical_decls["binders"]) + "]")
        .replace("@@EXPOSURE_DECLS@@", "[" + ",".join(physical_decls["exposure"]) + "]")
        .replace("@@SORT_LEVEL@@", str(level))
    )


def check_iteration_bound(run):
    ns = "Omega.Strengthening.Runtime.HeadMachine."
    usual = ("propext", "Classical.choice", "Quot.sound")
    bound = check_module(
        run, "RuntimeHeadBound",
        {
            ns + "finite_returned": ("propext",),
            **{ns + name: usual for name in (
                "application_rank", "row_rank", "step_decreases", "evaluate_stable",
                "evaluate_finishes", "normalize_finite_iff",
            )},
        },
        CACHE,
    )
    reject_in_theorem(
        run, bound, "OmitFinalHeadIteration",
        "remainingWork ids q budget < fuel", "remainingWork ids q budget ≤ fuel",
        "evaluate_stable",
    )


def check(lean, compiler, out, modules):
    run = module_runner(lean, out, modules)
    ns = "Omega.Strengthening.Runtime."
    usual = ("propext", "Classical.choice", "Quot.sound")
    check_module(
        run,
        "RuntimeTree",
        {ns + "scope_exact": ("propext", "Quot.sound"), ns + "graph_readback": usual},
        CACHE,
    )
    check_module(
        run,
        "RuntimeArena",
        {ns + "ordered_readback": usual, ns + "physical_readback": usual},
        CACHE,
    )
    judgment = check_module(
        run,
        "RuntimeJudgment",
        dict.fromkeys(
            (
                ns + name
                for name in (
                    "physical_typing_iff",
                    "physical_return",
                    "physical_keys",
                    "arena_handle_return",
                )
            ),
            usual,
        ),
        CACHE,
    )
    reject_in_theorem(
        run,
        judgment,
        "ReturnOriginalSubject",
        "PhysicalTyping read s q.context q.term k :=",
        "PhysicalTyping read s q.context q.term q.term :=",
        "arena_handle_return",
    )
    declarations = check_module(
        run,
        "RuntimeSignature",
        dict.fromkeys(
            (
                ns + name
                for name in (
                    "declaration_readback",
                    "signature_readback",
                    "named_result",
                    "authorized_physical_result",
                )
            ),
            usual,
        ),
        CACHE,
    )
    reject_in_theorem(
        run,
        declarations,
        "CertifyWithoutGrants",
        "found.all (fun i => grants.contains i) = true",
        "True",
        "authorized_physical_result",
    )
    reject_in_theorem(
        run,
        declarations,
        "ReturnTheBodyAsType",
        "Reads read entry.type x → Reads read k x",
        "Reads read k x → Reads read k x",
        "named_result",
    )
    paths = check_module(
        run,
        "RuntimeGrantPaths",
        {
            **dict.fromkeys(
                (
                    ns + name
                    for name in (
                        "physical_edges",
                        "physical_opaque",
                        "lift_key_path",
                        "lower_dense_path",
                        "key_declaration_paths",
                        "key_report_iff",
                        "authorized_key_result",
                    )
                ),
                usual,
            ),
            ns + "completed_physical_report": ("propext", "Quot.sound"),
        },
        CACHE,
    )
    reject_in_theorem(
        run,
        paths,
        "LosePathDeclarationIdentity",
        "roots (.declaration i) := by",
        "roots (.declaration (i + 1)) := by",
        "key_declaration_paths",
    )
    reject_in_theorem(
        run,
        paths,
        "ForgetRequestedTypeKey",
        "heapRoots [] q.term ids[e.val]",
        "heapRoots [] q.term q.term",
        "authorized_key_result",
    )
    prefix = check_module(
        run,
        "RuntimePrefix",
        {
            ns + "checked_from_result": ("propext", "Quot.sound"),
            **{
                ns + name: usual
                for name in ("prefix_signature", "project_prefix", "prefix_checks_form_signature")
            },
        },
        CACHE,
    )
    reject_in_theorem(
        run, prefix, "UseNextDeclaration", "actual.take i", "actual.take (i+1)",
        "prefix_checks_form_signature",
    )
    reject_in_theorem(
        run, prefix, "ReturnWrongDeclaredType",
        "Checks s .empty t T :=", "Checks s .empty t (.univ 0) :=", "checked_from_result",
    )
    application_map.check(run)
    app = check_module(
        run,
        "ApplicationWrites",
        {
            ns + "erase_plug": ("propext", "Quot.sound"),
            ns + "replaced_from_heap": ("propext", "Quot.sound"),
            **{
                ns + name: usual
                for name in (
                    "read_replaced",
                    "heap_application_write",
                    "application_write",
                    "compiled_application_history",
                    "arena_application_return",
                    "semantic_application_write",
                )
            },
        },
        CACHE,
    )
    application_map.reject_capture(run, app)
    reject_in_theorem(
        run,
        app,
        "ReturnApplicationSubject",
        "q.context q.term k :=",
        "q.context q.term q.term :=",
        "arena_application_return",
    )
    mir = compile_mir(compiler)
    reflexive_conversion.check(run, compiler, mir)
    # Build the positive checker that subsequent Lean modules import from
    # the same Rust MIR and operand schedule used for the negative controls.
    kernel = compiler / KERNEL
    check_schedule = Schedule(Graph(driver_body(mir)), (kernel / "typing.rs").read_text(encoding="utf8"),
                              (kernel / "term.rs").read_text(encoding="utf8"))
    public_entries.check_wrappers(mir)
    check_formed.handoffs(check_schedule)
    generated_check = check_formed.render(check_schedule)
    status, log = run("CheckFormed", generated_check)
    if status or "sorryAx" in log:
        raise RuntimeError(log)
    protocol = (HERE.parent / "driver_flow/check_formed_protocol.lean").read_text(encoding="utf-8-sig")
    status, log = run("CheckFormedProtocol", protocol)
    if status or "sorryAx" in log:
        raise RuntimeError(log)
    arena_cache_access.check(mir)
    signature_check.check(run, compiler, CACHE, mir)
    sort_calls.check(run, compiler, CACHE, mir)
    machine = check_module(
        run, "RuntimeHeadMachine",
        {ns + "HeadMachine." + name: ("propext",) for name in ("evaluate_trace", "returned", "sort_evidence")},
        CACHE,
    )
    reject_in_theorem(
        run, machine, "ReturnNormalizerInput", "Returned read ds h head", "Returned read ds h h", "returned",
    )
    check_iteration_bound(run)
    receiver = check_module(
        run, "RuntimeReceiver", {ns + "authorized_ordinary_writes": usual}, CACHE
    )
    reject_in_theorem(
        run, receiver, "ForgetRequestedRoot", "heapRoots [] q.term ids[e.val]",
        "heapRoots [] q.term q.term", "authorized_ordinary_writes",
    )
    root = check_module(
        run,
        "RuntimeCheck",
        {
            ns + "Root.equalRows_read": usual,
            ns + "Root.equalRows_exact": usual,
            **dict.fromkeys(
                (
                    ns + "Root." + name
                    for name in (
                        "physical_children",
                        "checked_structural",
                        "authorized_structural",
                    )
                ),
                usual,
            ),
        },
        CACHE,
    )
    reject_in_theorem(
        run,
        root,
        "ReadGoalAsInferred",
        "Reads read q.left t := by",
        "Reads read q.carrier t := by",
        "equalRows_read",
    )
    beta_readback.check(run)
    physical_source = variable_write.prepare(run)
    check_module(run, "SessionBindings", {}, CACHE)
    var_ns = ns + "VariableWrites."
    variable = check_module(run, "VariableWrites", {
        var_ns + "row_from_end": ("propext",),
        **{var_ns + name: usual for name in ("stored_stack", "variable_write", "recorded", "cached_result")},
    }, CACHE)
    variable_write.reject_distance(run, physical_source, variable)
    reject_in_theorem(
        run, root, "RequireIdenticalRootHandles",
        "equalRows v ds q = true ↔", "q.left = q.right ↔", "equalRows_exact",
    )
    heads = check_module(
        run, "RuntimeHeadCheck",
        {ns + "Root.signature_sorts": ("propext",), **{ns + "Root." + t: usual for t in (
            "returned_heads_convert", "comparison_converts", "checked_returned_heads", "authorized_returned_heads",
        )}}, CACHE,
    )
    reject_in_theorem(
        run, heads, "IgnoreRightHead", "⟨leftHead,rightHead,carrier⟩",
        "⟨leftHead,leftHead,carrier⟩", "returned_heads_convert",
    )
    check_module(run, "RuntimePiComparison", {ns + "Root." + name: usual for name in (
        "pi_receipt_converts", "checked_pi_receipt", "authorized_pi_receipt",
    )}, CACHE)
    binder = check_module(run, "PhysicalBinderWrites", {ns + "PhysicalBinderWrites." + name: usual
        for name in ("pi_write", "lambda_write", "recorded", "cached_result")}, CACHE)
    reject_in_theorem(run, binder, "WrongPiLevel", ".sort (max i j)", ".sort i", "pi_write")
    reject_in_theorem(run, binder, "WrongLambdaChild", "(.pi ids[a.val] y)", "(.pi ids[a.val] b)", "lambda_write")
    tree = check_module(run, "OrdinaryInference", {ns + "OrdinaryInference." + name: usual
        for name in ("applied", "typed")}, CACHE)
    reject_in_theorem(run, tree, "ExchangeCalleeAndArgument",
        "some (.apply f q.argument)", "some (.apply q.argument f)", "applied")
    check_module(run, "PhysicalApplicationMiss", {
        ns + "OrdinaryInference.Application.observed": ("propext", "Quot.sound"),
        ns + "OrdinaryInference.Application.typed_result": usual,
    }, CACHE)
    binder_program.check(run, compiler, CACHE, mir)
    leaf_cache.check(run, compiler, CACHE, mir)
    shared_cache.check(run, compiler, CACHE, mir)
    recursive = ns + "RecursiveInference."
    proof = check_module(run, "RecursiveInference", {recursive + name: usual for name in
        ("step_observed", "observed", "typed", "cached_observed", "replay_observed")}, CACHE)
    reject_in_theorem(run, proof, "UseUnpermittedHit",
        "permit xs scope h k = true", "permit xs scope h k = false", "replay_observed")
    exact = ("propext", "Quot.sound")
    check_module(run, "RecursiveRefinement", {recursive + name: exact for name in
        ("dispatch_extends", "step_extends")}, CACHE)
    agreement = check_module(run, "RecursiveCacheReplay", {
        recursive + "replay_agrees": exact, recursive + "checked": usual}, CACHE)
    reject_in_theorem(run, agreement, "ReturnInitialCache",
        "memoized read ids pre ops cache depth hs h st = some (k,last)",
        "memoized read ids pre ops cache depth hs h st = some (k,last.1,last.2.1,st.2.2)", "replay_agrees")
    check_module(run, "ScopedInference", {recursive + name: exact for name in ("scoped_all", "scoped_agrees")}, CACHE)
    check_module(run, "FiniteScopeReplay", {
        recursive + "open_hit_replay": exact, recursive + "scoped_finite": exact,
        recursive + "memoized_finite": usual}, CACHE)
    check_module(run, "HeadHistory", {ns + "HeadMachine." + name: exact for name in
        ("evaluate_preserves", "normalizeFinite_preserves")}, CACHE)
    check_module(run, "ApplicationHistory", {recursive + "application_history": exact}, CACHE)
    check_module(run, "BinderHistory", {recursive + "binder_history": usual}, CACHE)
    scope = ns + "ScopeHistory."
    check_module(run, "ScopeHistory", {scope + name: usual for name in
        ("closed_flag", "opened", "opened_from_scope", "recorded")}, CACHE)
    session = ns + "ScopeSession."
    scopes = check_module(run, "ScopeSession", {
        **{session + name: usual for name in ("final_path", "final_lookup", "restored_siblings", "physical_siblings")},
        session + "wrong_parent_refused": exact}, CACHE)
    reject_in_theorem(run, scopes, "ReparentSiblingScope",
        "⟨siblingEdges,[(firstBinder,1),(nextBinder,2)],2⟩",
        "⟨[(0,firstBinder),(1,nextBinder)],[(firstBinder,1),(nextBinder,2)],2⟩", "wrong_parent_refused")
    reject_in_theorem(run, scopes, "ReturnRootScope", "s.edges ev.scope = some ctx", "s.edges 0 = some ctx", "final_lookup")
    check_module(run, "ScopeHistoryExample", {
        scope + "Example.missing_summary_scoped": usual, scope + "Example.restored_request_recorded": usual,
        scope + "Example.cannot_promote_variable": exact}, CACHE)
    check_module(run, "CachePrimitives", {
        recursive + "WritesFrom.history": ("propext",),
        recursive + "CacheEffects.request": usual, recursive + "history_rank": ("propext",)}, CACHE)
    check_module(run, "ComparisonHistory", {
        recursive + "comparison_writes": exact, recursive + "writes_from_run": ("propext",),
        recursive + "comparison_history": exact}, CACHE)
    history = check_module(run, "RecursiveHistory", {recursive + name: usual for name in
        ("memoized_writes", "memoized_history", "from_empty", "scoped_writes", "scoped_from_empty")}, CACHE)
    reject_in_theorem(run, history, "AcceptUnwrittenInitialEntry",
        "(budget,s,fun _ => none)", "(budget,s,fun _ => some h)", "from_empty")
    reject_in_theorem(run, history, "ForgetIncomingTable",
        "∧ WritesFrom read v ds limit scopes st.2.2 last.2.2",
        "∧ WritesFrom read v ds limit scopes (fun _ => none) last.2.2", "memoized_writes")
    driver = HERE.parent / "driver_flow"
    flat = "Omega.DriverFlow.Handles.FlatWrites."
    writes = check_module(run, "FlatWrites", {
        **{flat + name: ("propext",) for name in
           ("write_at", "every_write", "Recorded.tables", "shared_child", "incoming_frame")},
        flat + "Recorded.invocation": ("propext", "Quot.sound"),
    }, driver)
    reject_in_theorem(run, writes, "LoseEarlierWrites",
        "Recorded first last w newer older", "Recorded first last w newer []", "every_write")
    trace = "Omega.DriverFlow.RootCheck.CallTrace."
    calls = check_module(run, "CallTrace", {
        trace + "captured": ("propext",), trace + "original": ("propext",),
        trace + "ready_pairs": ("propext", "Quot.sound"),
    }, driver)
    reject_in_theorem(run, calls, "ReverseMatchedReturns",
        "(rs.map Returned.write).reverse = hist", "rs.map Returned.write = hist", "ready_pairs")
    check_module(run, "SessionInference", {ns + "SessionInference." + name: usual for name in ("evidence", "inferred", "returned_typing")}, CACHE)
    check_module(run, "MatchedWrites", {ns + "MatchedWrites." + name: usual for name in
        ("paired_writes", "from_execution")}, CACHE)
    check_module(run, "CheckFormedSound", {
        **{ns + "CheckFormedSound." + name: usual for name in ("from_graph", "checked", "checked_terms")},
        ns + "CheckFormedSound.formed_goal": ("propext", "Quot.sound"),
    }, CACHE)

    check_formed_mutations.check(run, generated_check)
    effect = ns + "CheckFormedEffects."
    check_module(run, "CheckFormedEffects", {
        **{effect + name: usual for name in ("head_reduces", "sort_reduces", "effects_of_primitives", "effects", "ordinary")},
        effect + "Example.inferred_redex": ("propext", "Quot.sound"),
    }, CACHE)
    bound = check_module(run, "CheckFormedBound", {ns + "CheckFormedBound." + name: usual for name in
        ("lambda_rank", "completed_at", "finite_iff", "stable")}, CACHE)
    reject_in_theorem(run, bound, "DropLastWitnessLevel",
        "(ids.idxOf w + 1) ctx w goal start", "(ids.idxOf w) ctx w goal start", "finite_iff")
    check_module(run, "RecordedScopes", {ns + "RecordedScopes." + name: usual for name in ("paths", "evidence")}, CACHE)
    check_module(run, "CheckSessionInference", {ns + "CheckSessionInference." + name: usual for name in
        ("bindings", "inferred", "inferred_recorded")}, CACHE)
    reachable = ns + "CheckFormedReachable."
    check_module(run, "CheckFormedReachable", {
        reachable + "checked": usual, reachable + "Example.checks_universe": usual,
        reachable + "Example.mismatch_invalidates": (), reachable + "Example.unreachable_inference": ("propext",),
    }, CACHE)
    compare = check_module(run, "RecursiveComparison", {recursive + "recursive_comparison_writes": usual}, CACHE)
    reject_in_theorem(run, compare, "ForgetComparisonInputHistory",
        "st.2.2 last.2.2 := by", "(fun _ => none) last.2.2 := by", "recursive_comparison_writes")
    public_entries.check(run, compiler, CACHE, mir)
    checked = check_module(run, "CheckSession", {ns + "CheckSession." + name: usual for name in
        ("head_preserves", "sort_preserves", "preserved", "checked", "body_checked", "authorized")}, CACHE)
    reject_in_theorem(run, checked, "AuthorizeIgnoringCallerGoal",
        "ids[e.val] middle = (true,finish)", "ids[h.val] middle = (true,finish)", "authorized")
    transcript_check.check(run, compiler, out)
    handle = "Omega.DriverFlow.ObservedHandleStep."
    check_module(run, "ObservedHandleStep", {
        **{handle + name: exact for name in ("single_sound", "single_frames", "advance_sound")},
        **{handle + "Examples." + name: ("propext",) for name in
           ("compiled_child_store", "wrong_return_or_pop", "compiled_hit")},
    }, driver)
    check_module(run, "ObservedInvocation", {
        "Omega.DriverFlow.ObservedInvocation." + name: exact for name in
        ("cut_sound", "cut_cache", "fresh_leaf_segment")
    }, driver)
    check_module(run, "ObservedScopeStep", {
        "Omega.DriverScope.ObservedScopeStep." + name: usual for name in
        ("advanceRule_sound", "Example.saved_prefix_checked", "Example.guarded_frames_checked")
    }, driver)
    check_module(run, "RecordedScheduler", {
        **{"Omega.DriverFlow.RecordedScheduler." + name: usual for name in
           ("accepts_sound", "tick_direct", "tick_carrier", "direct_adjacent", "replay_direct_adjacent")},
        **{"Omega.DriverFlow.RecordedScheduler." + name: ("propext",) for name in
           ("fallback_iff", "Example.direct_controls")}
    }, driver)
    pairs = paired_routes.project(check_schedule, mir)
    status, log = run("PairedRoutes", paired_routes.render(pairs))
    if status or "sorryAx" in log:
        raise RuntimeError(log)
    check_module(run, "SchedulerCapture", {ns + "SchedulerCapture.of_accepted": usual}, CACHE)
    check_module(run, "StampedInference", {ns + "StampedInference.read_sound": exact,
        ns + "StampedInference.read_iff": usual}, CACHE)
    check_module(run, "ValidateInference", {}, CACHE)
    check_module(run, "ObservedLeafReturn", {ns + "ObservedLeafReturn.observed": exact,
        ns + "ObservedLeafReturn.fresh_observed": usual, ns + "ObservedLeafReturn.child": usual}, CACHE)
    check_module(run, "InferenceAlignmentReplay", {ns + "InferenceAlignmentReplay." + name: exact
        for name in ("tree_sound", "call", "call_ordered")}, CACHE)
    allocation = ns + "RecursiveInference.RecordedAllocation."
    check_module(run, "RecordedAllocation", {
        **{allocation + n: exact for n in ("law", "vacant", "changed_generation_refused")},
        allocation + "unknown_summary": (),
    }, CACHE)
    ordinary = ns + "RecursiveInference.OrdinaryAllocation."
    check_module(run, "OrdinaryAllocation", {
        **{ordinary + n: exact for n in ("rebuild_iff", "advance_preserves", "flags_exact")},
        ordinary + "origins": (),
    }, CACHE)
    recorded = ns + "RecursiveInference.RecordedHistory."
    check_module(run, "RecordedHistory", {
        **{recorded + "Capture." + name: exact for name in ("raw_law", "writes", "state_at", "final_state")},
        **{recorded + "Capture." + name: usual for name in ("final_read", "history")},
        recorded + "Example.generation_and_coverage": ("propext",),
    }, CACHE)
    output = run_public(compiler, out, "ordinary_cases.rs", ("ordinary_row.rs", "pi_comparison.rs", "binder_writes.rs", "inference_tree.rs"))
    if "nested Pi comparison: conversion and certificate accepted the beta codomain; refused the other binder and domain" not in output.splitlines():
        raise RuntimeError(output)
    if "lambda certificate: converted the written domain, allocated no Pi during check, refused the wrong body" not in output.splitlines():
        raise RuntimeError(output)
    scope_fixture, scheduler_runs = scope_observer.run(compiler, out, output)
    example = fixture(output) + "\n" + scope_fixture
    example += "\n" + (HERE / "AlignedInferenceExample.lean.in").read_text(encoding="utf8")
    example += "\n" + (HERE / "PhysicalScopeDriverExample.lean.in").read_text(encoding="utf8")
    for module in ("Logged", "History", "Driver", "Compared", "Alignment", "Return"):
        example += "\n" + (HERE / f"NamedCheck{module}.lean.in").read_text(encoding="utf8")
    example = example.replace("@@MEASURED_RUNS@@", scheduler_trace.render(scheduler_runs, pairs))
    example += "\n" + named_check_grant.run(compiler, out, output)
    status, log = run("RuntimeExample", example)
    if status or "sorryAx" in log:
        raise RuntimeError(log)
    transcript_reports = {
        "InferenceDepthExample.observed_profiles": ("propext",),
        "InferenceDepthExample.observed_physical_scopes": usual,
        "InferenceDepthExample.observed_variable_scopes": usual,
        "RecursiveCacheExample.shared_lookup_valid": exact,
        "RecursiveCacheExample.shared_measured_depth": exact,
        "RecursiveCacheExample.shared_alignment": exact,
        "RecursiveCacheExample.measured_physical_execution": usual,
        "RecursiveCacheExample.swapped_siblings_refused": usual,
        "RecursiveCacheExample.changed_input_refused": usual,
        "InferenceTree.ArenaCache.carrier_scheduled": ("propext",),
        **{"NamedCheckLogged." + name: exact for name in ("reported_tables", "computed_all", "logged", "rawLogged", "wrong_private_carrier")},
        "NamedCheckLogged.inference_observed": usual,
        "NamedCheckLogged.wrong_previous_table": ("propext",),
        "NamedCheckLogged.compared": usual,
        "NamedCheckLogged.measured_carrier_returns": usual,
        "NamedCheckLogged.observed_literal_heap": exact,
        "NamedCheckLogged.observed_name_return": exact,
        "NamedCheckLogged.observed_variable_return": usual,
        **{"NamedCheckHistory." + name: usual for name in ("evidence", "history", "all_insertions")},
        "NamedCheckHistory.physical": exact,
        **{"NamedCheckDriver." + name: usual for name in ("compiled_check", "physical_check", "cache_stamps",
            "wrong_check_refused", "changed_verdict_refused", "changed_store_refused")},
        "NamedCheckDriver.public_question": exact,
        "NamedCheckDriver.measured_runs": (),
        "NamedCheckAlignment.driver_forest": usual,
        **{"NamedCheckAlignment." + name: exact for name in
           ("measured_input", "measured_callbacks", "altered_split_refused")},
        **{"NamedCheckAlignment." + name: exact for name in ("direct", "direct_ordered", "parent_ok",
            "wrong_table", "measured_positions", "reversed_children_refused", "private_carrier_outside_parent",
            "changed_parent_table_refused")},
        "NamedCheckReturn.replay_of_acceptance": usual,
        "NamedCheckReturn.actual_check": exact,
        "NamedCheckReturn.captured": usual,
        "NamedCheckReturn.checked": usual,
        "NamedCheckGrant.physical_roots": (),
        **{"NamedCheckGrant." + name: ("propext",) for name in (
            "through_definition_body", "reported_missing", "empty_policy_refused")},
        **{"NamedCheckGrant." + name: exact for name in ("projected_signature", "formed", "closure")},
        **{"NamedCheckGrant." + name: usual for name in ("checked", "allowed")},
        "NamedCheckHeap.captured_heaps": usual,
        "NamedCheckHeap.sameFlags": exact,
        "AllocationEdges.measured": exact,
        "AllocationEdges.missing_and_false": ("propext",),
        "NamedCheckHeap.flags_from_rows": (),
        **{"NamedCheckHeap." + name: () for name in ("same_callbacks", "all_cache_steps", "public_return", "wrong_carrier_heap_refused")},
        "SummaryTrace.physical_summary_trace": usual,
        "SummaryTrace.incorrect_summary_refused": (),
        "SummaryTrace.altered_insertion_refused": (),
        "SummaryTrace.measured_domain_closed": usual,
        "SummaryTrace.allocation_roster": usual,
        "SummaryTrace.measured_local_execution": usual,
        "SummaryTrace.measured_request_run": usual,
        "SummaryTrace.request_dispatch_refused": exact,
        "SummaryTrace.shifted_rows_observed": exact,
        "SummaryTrace.wrong_parent_allocation_refused": usual,
        "SummaryTrace.allocation_receipt": usual,
        "SummaryTrace.returned_pi_allocated": usual,
        "CheckJournal.checked_callbacks": ("propext",),
        "CheckJournal.ordered_positions": ("propext",),
        "CheckJournal.direct_callbacks": ("propext",),
        **{"InferenceTree.ArenaCache." + name: usual for name in
           ("carrier_formation", "after_comparison", "observed_result", "lost_carrier", "wrong_substitution",
            "carrier_callback", "carrier_comparison_receipt")},
    }
    for name, axioms in transcript_reports.items():
        expected = f"'{ns}Example.{name}' depends on axioms: [{', '.join(axioms)}]"
        if not axioms:
            expected = f"'{ns}Example.{name}' does not depend on any axioms"
        if expected not in " ".join(log.split()):
            raise RuntimeError(f"Missing axiom report for {name}:\n{log}")
    shared_check = f"'{ns}Example.CheckSessionExample.shared_check' depends on axioms: [propext, Quot.sound]"
    if shared_check not in " ".join(log.split()):
        raise RuntimeError(f"Missing axiom report for the shared check:\\n{log}")
    for theorem in ("RecursiveCacheExample.shared_lambda_from_empty", "ScopedCacheExample.shifted_hit",
                    "ScopedCacheExample.dynamic_parent_and_hit", "ScopedCacheExample.observed_public_parent",
                    "RecursiveCacheExample.observed_shared_hit", "ScopedCacheExample.observed_public_table",
                    "RecursiveCacheExample.measured_cache_writes", "RecursiveCacheExample.measured_execution_writes",
                    "InferenceTree.CarrierCache.public_carrier_history"):
        expected = f"'{ns}Example.{theorem}' depends on axioms: [{', '.join(usual)}]"
        if expected not in " ".join(log.split()):
            raise RuntimeError(f"Missing axiom report for {theorem}:\\n{log}")
    # Replay the emitted comparator with the right-hand budget restored to
    # its value before the left call. Preserve the actual post-left heap.
    from soundness.driver_flow.compare_heads import extraction, render
    from soundness.levels.check_rust import replace_once

    forms, tags = extraction(mir, (kernel / "typing.rs").read_text(encoding="utf8"),
                             (kernel / "term.rs").read_text(encoding="utf8"))
    template = (HERE.parent / "driver_flow/CompareProgram.lean.in").read_text(encoding="utf8")
    generated = render(template, tags, forms)
    body = generated[generated.index("def run "):generated.index("end Omega.DriverFlow.CompareProgram")]
    body = replace_once(body, "def run ", "def resetRun (restore : S → S → S) ")
    body = replace_once(body, "ops.head s2 right", "ops.head (restore s0 s2) right")
    query = heads[heads.index("abbrev compareQuery "):heads.index("theorem comparison_converts ")]
    query = replace_once(query, "abbrev compareQuery ", "abbrev resetQuery ")
    query = replace_once(query, "CompareProgram.run ", "CompareProgram.resetRun "
                         "(fun (before after : ComparisonState σ) => match before,after with | some (b,_),some (_,s) => some (b,s) | _,_ => none) ")
    injected = ("namespace Omega.DriverFlow.CompareProgram\n" + body + "\nend Omega.DriverFlow.CompareProgram\n"
                "namespace Omega.Strengthening.Runtime.Root\n"
                "open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck\n"
                + query + "\nend Omega.Strengthening.Runtime.Root\n")
    example = replace_once(example, "namespace Omega.Strengthening.Runtime.Example\n",
                           injected + "namespace Omega.Strengthening.Runtime.Example\n")
    probe = example[example.index("private def compareExample "):example.index("private def compareReductions ")]
    probe = replace_once(probe, "def compareExample ", "def resetExample ")
    probe = replace_once(probe, "Root.compareQuery ", "Root.resetQuery ")
    example = replace_once(example, "private def compareReductions := compareExample ",
                           probe + "private def compareReductions := resetExample ")
    assertions = [i for i, s in enumerate(example.splitlines(), 1) if s.startswith("example : compareReductions ")]
    status, log = run("ResetRightBudget", example)
    if (len(assertions) != 2 or not status or log.count(": error:") != 2
            or any(f".lean:{line}:" not in log for line in assertions)
            or log.count("proved that the proposition") != 2):
        raise RuntimeError("A reset budget must change both budget observations:\n" + log)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--modules", type=Path, nargs="+", required=True)
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out, args.modules)
