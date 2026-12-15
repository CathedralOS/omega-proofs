"""Check synchronization theorems and optionally project compiler operations."""
import os
from pathlib import Path
import tempfile

import verify
from . import psi, psi_compiler, psi_coop, psi_guard, psi_native, psi_nested, psi_parallel, psi_portable, psi_production
from .projection import RUST, COMPACT, HELD, CONTINUATION, ACTIVATION, STORAGE, LOCATION, TRANSFER, ANALYZER, CHECK, SEAL, EXTRACT, WIRE, FOUNDATION, PROGRESS, PSI, CODEC, OUTPUT, WASM, DRIVER, EVIDENCE, ENCODER, project


def negatives(compiler, lean, out, env):
    """An altered operator must break the corresponding equality in Lean."""
    controls = [
        (WIRE, "first > 0 && first <= live", "first >= 0 && first <= live", "projectedLiveSpan"),
        (WIRE, "count - 1 <= live - first", "count - 1 < live - first", "projectedLiveSpan"),
        (WIRE, "tag == |wire|::P_OP_TASK_START", "tag == |wire|::P_OP_TASK_CONTROL", "projectedEntersBody"),
        (CODEC, "P_OP_TASK_START: u8 = 182;", "P_OP_TASK_START: u8 = 181;", "projectedEntersBody"),
        (DRIVER, "wprog.progress_root == cs.replay_root", "wprog.progress_root != cs.replay_root", "projectedWasmAppend"),
        (WASM, "&& wprog.funcs[slot].is_main", "&& !wprog.funcs[slot].is_main", "projectedWasmStart"),
        (WASM, "wprog.progress_root == (wprog.funcs[slot]", "wprog.progress_root != (wprog.funcs[slot]", "projectedWasmStart"),
        (ENCODER, "m.progress_root == cs.replay_root", "m.progress_root != cs.replay_root", "projectedPsiAppend"),
        (CODEC, "m.progress_root == m.entry_machine_id", "m.progress_root != m.entry_machine_id", "projectedPsiStart"),
        (OUTPUT, "!out.progress_bound ||", "!out.progress_bound &&", "projectedNativeAppend"),
        (OUTPUT, "out.progress_root == entry", "out.progress_root != entry", "projectedNativeStart"),
        (SEAL, "!base.ok", "base.ok", "projectedSeal"),
        (SEAL, "rc == PUB_OK", "rc != PUB_OK", "projectedSeal"),
        (SEAL, "match |evidence|::matches_providers", "match !|evidence|::matches_providers", "projectedSeal"),
        (EVIDENCE, "implementation: prov.prov_decl[i]", "implementation: prov.slot_decl[i]", "projectedBindingAt"),
        (EVIDENCE, "target: prov.target_id[i]", "target: prov.prov_kind[i]", "projectedBindingAt"),
        (EVIDENCE, "saved.entry = prov.entry_decl", "saved.entry = prov.count", "projectedCapture"),
        (EVIDENCE, "saved.task_limit = prov.task_runtime_wcsu_limit", "saved.task_limit = prov.wcsu_limit_bytes", "projectedCapture"),
        (EVIDENCE, "prov.ok && prov.count", "prov.ok || prov.count", "projectedCapture"),
        (EVIDENCE, "a.implementation == b.implementation", "a.implementation != b.implementation", "projectedBinding"),
        (EVIDENCE, "a.arguments == b.arguments", "a.arguments != b.arguments", "projectedBinding"),
        (EVIDENCE, "a.entry == b.entry", "a.entry != b.entry", "projectedProviders"),
        (EVIDENCE, "a.count < 64", "a.count <= 64", "projectedProviders"),
        (EVIDENCE, "a.plan == b.plan", "a.plan != b.plan", "projectedProviders"),
        (EVIDENCE, "a.bound && b.bound", "a.bound || b.bound", "projectedProviders"),
        (EVIDENCE, "&& same_providers(@prog.private_image", "|| same_providers(@prog.private_image", "projectedPublication"),
        (EVIDENCE, "op == |psi|::OP_CALL ||", "op != |psi|::OP_CALL ||", "projectedProtocol"),
        (EVIDENCE, "op >= |psi|::OP_PARK", "op > |psi|::OP_PARK", "projectedProtocol"),
        (PROGRESS, "rem > 0 && did", "rem >= 0 && did", "projectedAllowed"),
        (PROGRESS, "mem.steps < 8192 && depth", "mem.steps <= 8192 && depth", "projectedAllowed"),
        (PROGRESS, "OP_RETURN && depth == 0", "OP_RETURN && depth != 0", "projectedRoot"),
        (PROGRESS, "transition next.cont {", "transition !next.cont {", "projectedSelect"),
        (PROGRESS, "_ -> fail(mem, UNPROVED, pos)", "_ -> true", "projectedSelect"),
        (CONTINUATION, "whole_borrow(arg).is_some_and(|place| shared.get(&place).is_some())",
         "whole_borrow(arg).is_some_and(|place| shared.get(&place).is_none())", "projectedPasses"),
        (CONTINUATION, "if shared_borrow(arg, shared) {\n            next.insert",
         "if !shared_borrow(arg, shared) {\n            next.insert", "projectedSend"),
        (LOCATION, "if self.path.is_empty() => home.local_id()", "if !self.path.is_empty() => home.local_id()", "projectedWhole"),
        (LOCATION, ".all(|w| matches!(w.value.allocation, Allocation::SharedInput(_)))",
         ".any(|w| matches!(w.value.allocation, Allocation::SharedInput(_)))", "projectedExternal"),
        (LOCATION, "homes.iter().all(|w| {", "homes.iter().any(|w| {", "projectedAsync"),
        (STORAGE, "&& !self.async_shared_allocations.contains(&id)",
         "&& self.async_shared_allocations.contains(&id)", "projectedMark"),
        (CONTINUATION, "if *parent != incoming", "if *parent == incoming", "projectedParent"),
        (CONTINUATION, "arg.path.is_empty() && arg.access !=", "arg.path.is_empty() && arg.access ==", "projectedBorrow"),
        (CONTINUATION, "arg.path.is_empty() && arg.access !=", "!arg.path.is_empty() && arg.access !=", "projectedBorrow"),
        (CHECK, "block < target && target <= count", "block <= target && target <= count", "projectedTarget"),
        (CHECK, "block < target && target <= count", "block < target && target < count", "projectedTarget"),
        (CHECK, "&& forward_target(block, operation.imm", "|| forward_target(block, operation.imm", "projectedForward"),
        (CHECK, "forward_target(block, operation.arg0,", "forward_target(block, operation.arg1,", "projectedForward"),
        (CHECK, "op == |psi|::OP_TASK_START", "op == |psi|::OP_TASK_CONTROL", "projectedReentry"),
        (CHECK, "op == |psi|::OP_ACT_OP", "op == |psi|::OP_PARK", "projectedReentry"),
        (CHECK, "row.owner as u64 == callee", "row.owner as u64 != callee", "projectedUnit"),
        (CHECK, "calls || (live && call)", "calls && (live && call)", "projectedCall"),
        (CHECK, "!found.calls && has_forward_control_flow", "found.calls && has_forward_control_flow", "projectedLeaf"),
        (CONTINUATION, "(machine_id, block_id, first),", "(machine_id, block_id, 0),", "projectedSuffix"),
        (CONTINUATION, ".all(|(place, _)| shared.get(place).is_some())",
         ".any(|(place, _)| shared.get(place).is_some())", "projectedSkip"),
        (CONTINUATION, "previous.retain(|place, _| shared.get(place).is_some());",
         "previous.retain(|place, _| shared.get(place).is_none());", "projectedMerge"),
        (ANALYZER, "if self == other {", "if self != other {", "projectedMaskJoin"),
        (ANALYZER, "(false, true) => Self::Unmasked", "(false, true) => Self::Masked", "projectedReturn"),
        (ANALYZER, "saw_must_unmasked = mask == MaskState::Unmasked",
         "saw_must_unmasked = mask == MaskState::MayUnmasked", "projectedInitial"),
        (ANALYZER, "block_saw_must_unmasked[entry_idx] = Some(false)",
         "block_saw_must_unmasked[entry_idx] = Some(true)", "projectedInitial"),
        (EXTRACT, "inst.arg0 == 1)", "inst.arg0 != 1)", "projectedMay"),
        (EXTRACT, "erased -> saw,", "erased -> true,", "projectedEnable"),
        (EXTRACT, "arg == |psi|::ASM_OP_CLI) -> false", "arg == |psi|::ASM_OP_CLI) -> true", "projectedEnable"),
        (CHECK, "g.thread_mask_claims | bit", "g.thread_mask_claims & bit", "projectedAcquire"),
        (EVIDENCE, "graph.thread_unmasked_mask | graph.thread_mask_claims",
         "graph.thread_unmasked_mask & graph.thread_mask_claims", "projectedPossible"),
        (EVIDENCE, "direct | graph.irq_lock_mask", "direct & graph.irq_lock_mask", "projectedRow"),
        (EVIDENCE, "exposed & bit", "exposed | bit", "projectedRow"),
        (CHECK, "g.thread_unmasked_mask | held", "g.thread_unmasked_mask & held", "projectedExposure"),
        (EVIDENCE, "graph.irq_lock_mask & possible_exposure(graph)",
         "graph.irq_lock_mask | possible_exposure(graph)", "projectedDisjoint"),
        (EVIDENCE, "&& irq_disjoint(@prog.deadlock)", "|| irq_disjoint(@prog.deadlock)", "projectedPublication"),
        (HELD, "a.condition < b.condition", "a.condition <= b.condition", "projectedBefore"),
        (HELD, "a.condition == b.condition", "a.condition != b.condition", "projectedSame"),
        (TRANSFER, "cond.matches(scalar) != Some(false)", "cond.matches(scalar) == Some(false)", "projectedKeep"),
        (CHECK, "held | bit, try_val", "held & bit, try_val", "Extraction.acquire"),
        (CHECK, "held | bit, 0, 0,", "held & bit, 0, 0,", "Extraction.acquire"),
        (CHECK, "held | try_bit,", "held & try_bit,", "Extraction.acquire"),
        (CHECK, "held & (~bit)\n", "held | (~bit)\n", "Extraction.release"),
        (CHECK, "held & (~bit), lid", "held | (~bit), lid", "Extraction.release"),
        (CHECK, "graph.edge_adj[current] | bit", "graph.edge_adj[current] & bit", "Extraction.insert"),
        (CHECK, "prev_h | held", "prev_h & held", "Extraction.merge"),
        (EVIDENCE, "graph.order_rank[dst] < rank", "graph.order_rank[dst] <= rank", "projectedTargets"),
        (EVIDENCE, "(row & 1) == 0", "(row & 1) != 0", "projectedRows"),
        (EVIDENCE, "graph.edge_adj[0] == 0", "graph.edge_adj[0] != 0", "projectedOrder"),
        (EVIDENCE, "closed_order(@prog.deadlock) &&", "closed_order(@prog.deadlock) ||", "projectedPublication"),
        (EVIDENCE, "&& op <= |psi|::OP_LOCK_TRY", "&& op < |psi|::OP_LOCK_TRY", "projectedProtocol"),
        (EVIDENCE, "op >= |psi|::OP_ATOMIC_LOAD", "op > |psi|::OP_ATOMIC_LOAD", "projectedProtocol"),
        (EVIDENCE, "local.owner == did", "local.owner != did", "projectedLocal"),
        (EVIDENCE, "local.owner == 0", "local.owner != 0", "projectedLocal"),
        (EVIDENCE, "&& matches_local(prog", "|| matches_local(prog", "projectedPublication"),
        (EVIDENCE, "available & required", "available | required", "projectedCovers"),
        (EVIDENCE, "witness.handlers) &&", "witness.handlers) ||", "projectedRetention"),
        (EVIDENCE, "witness.exposed) &&", "witness.exposed) ||", "projectedRetention"),
        (EVIDENCE, "retained_rows(graph, witness, 15)", "retained_rows(graph, witness, 14)", "projectedRetention"),
        (EVIDENCE, "&& retains_order(@prog.deadlock, @cs.order_evidence)", "|| retains_order(@prog.deadlock, @cs.order_evidence)", "projectedPublication"),
        (EVIDENCE, "h.blocks as u64 == ir.block_count", "h.blocks as u64 != ir.block_count", "projectedHeader"),
        (EVIDENCE, "x.imm == y.imm", "x.imm != y.imm", "projectedStep"),
        (EVIDENCE, "row.term as u64 == b.term_inst", "row.term as u64 != b.term_inst", "projectedBlock"),
        (EVIDENCE, "arg.offset == ir.call_arg_offs[i]", "arg.offset != ir.call_arg_offs[i]", "projectedArg"),
        (EVIDENCE, "cs.replay_decl == ir.decl_id", "cs.replay_decl != ir.decl_id", "projectedPublication"),
        (PROGRESS, "scope.readers[word] |", "scope.readers[word] &", "projectedRecord"),
        (PROGRESS, "scope.readers[word] &", "scope.readers[word] |", "projectedContains"),
        (PROGRESS, "op == |psi|::OP_ATOMIC_SWAP || op == |psi|::OP_ATOMIC_CAS",
         "op == |psi|::OP_ATOMIC_STORE || op == |psi|::OP_ATOMIC_CAS", "projectedRead"),
        (WIRE, ">> 8) & 15) != 2", ">> 8) & 15) == 2", "projectedObservation"),
        (ENCODER, "72 -> a0_is_bor_ptr | (2u64", "72 -> a0_is_bor_ptr | (3u64", "projectedEncoding"),
        (WIRE, "extra < UNPROVED - total", "extra > UNPROVED - total", "Wire.unproved"),
        (FOUNDATION, "cs.ok && cs.open_sync_inst == 0", "cs.ok && cs.open_sync_inst != 0",
         "pending"),
        (RUST, "value < held", "value <= held", "projectedRust"),
        (COMPACT, "pending & |mc|::bit_u64(node)", "pending | |mc|::bit_u64(node)", "projectedCompact"),
        (CHECK, "g.missing & (~sbit)", "g.missing | (~sbit)", "Signals.transfer"),
        (CHECK, "previous_missing | g.missing", "previous_missing & g.missing", "Signals.join"),
        (CHECK, "g.unowned & (~bit)", "g.unowned | (~bit)", "Ownership.acquire"),
        (CHECK, "g.unowned & (~try_bit)", "g.unowned | (~try_bit)", "Ownership.acquire"),
        (CHECK, "g.unowned | bit", "g.unowned & bit", "Ownership.release"),
        (CHECK, "previous_unowned | unowned", "previous_unowned & unowned", "Ownership.join"),
        (CHECK, "g.unowned & bit", "g.unowned | bit", "Ownership.missing"),
        (CHECK, "g.missing & signal", "g.missing | signal", "Signals.pending"),
    ]
    originals = {path: (compiler / path).read_text(encoding="utf-8")
                 for path in (RUST, COMPACT, HELD, CONTINUATION, ACTIVATION, STORAGE, LOCATION, TRANSFER, ANALYZER, CHECK, SEAL, EXTRACT, WIRE, FOUNDATION, PROGRESS, PSI, CODEC, OUTPUT, WASM, DRIVER, EVIDENCE, ENCODER)}
    with tempfile.TemporaryDirectory(prefix="projection-") as temp:
        root = Path(temp)
        for path, source in originals.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(source, encoding="utf-8")
        for path, old, new, term in controls:
            source = originals[path]
            if source.count(old) != 1:
                raise ValueError(f"Expected one expression for {term}")
            (root / path).write_text(source.replace(old, new), encoding="utf-8")
            test = out / "Altered.lean"
            test.write_text(project(root), encoding="utf-8")
            (root / path).write_text(source, encoding="utf-8")
            report = verify.run([lean, test.name], cwd=out, env=env, expected=(1,))
            # These comparisons recurse on the row and column indices.
            # A changed operator leaves the corresponding induction goal open.
            recursive = {"projectedTargets": "targetsMatch", "projectedRows": "rowsMatch",
                         "projectedOrder": "orderMatches"}
            if term in recursive:
                mismatch = ("error: unsolved goals" in report and
                            f"'{recursive[term]}' depends on axioms: [propext, sorryAx," in report)
            else:
                mismatch = "Tactic `rfl` failed" in report and term in report
            if not mismatch:
                raise RuntimeError(f"Unexpected rejection for {term}: {report}")


def check(lean, out, check_theorems, compiler=None):
    """Check the language-level progress rules independently of a compiler build."""
    psi_native.check_baseline()
    psi_coop.check_boundary()
    psi_parallel.check_boundary()
    psi_compiler.check_boundary()
    source = Path(__file__).resolve().parent
    out.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "LEAN_PATH": str(out)}
    expected = ("propext", "Quot.sound")
    classical = ("propext", "Classical.choice", "Quot.sound")
    for module, theorems in {
        "Deadlock": {
            "ranks_exclude_partial_deadlock": expected,
            "lock_ranks_sound": expected,
            "lock_layers_sound": expected,
            "monotone_replay_sound": expected,
        },
        "Capacity": {
            "Capacity.retention_bound": ("propext",),
            "Capacity.no_blocked_pool": expected,
        },
        "PeerStops": {
            "Capacity.stop_covered": expected,
            "Capacity.peers_covered": expected,
            "Capacity.peak_bounds_execution": expected,
            "Capacity.scan_exact": ("propext",),
        },
        "LockKernels": {
            "Rust.no_closed_chain": expected,
            "Compact.no_closed_chain": classical,
            "Compact.expanded_chain_impossible": classical,
        },
        "SignalPaths": {
            "Signals.missing_invariant": expected,
            "Signals.every_reachable_wait_ready": expected,
        },
        "Wake": {"Wake.guaranteed_wake": classical, "Wake.handler_wakes": classical},
        "Ownership": {"Ownership.release_owned": classical},
        "SignalMasks": {"Signals.stable_wait_ready": classical},
        "Composition": {"Composition.no_partial_deadlock": expected},
        "Readers": {"Readers.scope_exact": classical},
        "Atomic": {"Atomic.read_preserved": classical, "Atomic.scan_covers": classical},
        "Wire": {
            "Wire.collected_closed": classical,
            "Wire.prefix_covered": expected,
            "Wire.dispatched_live": classical,
            "Wire.worker_charged": classical,
            "Wire.budget_permuted": ("propext",),
            "Wire.verdict_closed": classical,
            "Wire.charge_exact": expected,
            "Wire.settled_stable": classical,
            "Wire.no_unbounded_retry": classical,
            "Wire.observations_bounded": classical,
        },
        "Admission": {"Admission.published_read": classical},
        **psi.MODULES,
        **psi_nested.MODULES,
        **psi_portable.MODULES,
        **psi_production.MODULES,
        **psi_native.MODULES,
        **psi_coop.MODULES,
        **psi_parallel.MODULES,
        **psi_compiler.MODULES,
        **psi_guard.MODULES,
        "PsiGuardSource": {f"Psi.GuardSource.{k}": classical for k in (
            "check_exact", "mark_matches", "ordinary_matches", "start_guarded",
            "dispatch_plain", "raw_denied", "frames_live", "resume_bounded",
        )},
        "PsiGuardInventory": {f"Psi.GuardInventory.{k}": classical for k in (
            "accept_exact", "file_covered", "public_exact", "call_counts",
            "restricted_path", "public_root",
        )},
        "PsiGuardResidual": {
            **{f"Psi.GuardResidual.{k}": classical for k in (
                "coverage", "reviewed", "gate_clear", "provider",
            )},
            "Psi.GuardResidual.tag_exact": ("propext", "Quot.sound"),
            "Psi.GuardResidual.header": ("propext", "Quot.sound"),
        },
        "PsiIsolation": {
            "Psi.V3.routes_disjoint": classical,
            "Psi.V3.raw_gate_clear": classical,
            "Psi.V3.no_raw_resume": classical,
            "Psi.V3.evidence_disjoint": ("propext", "Quot.sound"),
            "Psi.V3.raw_exclusion": classical,
        },
        **psi_compiler.TARGETS,
        "Order": {"Order.strict_descent": classical, "Order.deadlock_free": classical},
        "Extraction": {"Extraction.coverage": classical, "Extraction.merged_edges": classical},
        "Interrupt": {
            "Interrupt.collected": classical,
            "Interrupt.no_conflict": classical,
            "Interrupt.preemption_descends": classical,
        },
        "MaskEvidence": {
            "MaskEvidence.initial_sound": ("propext",),
            "MaskEvidence.join_covers": ("propext",),
            "MaskEvidence.return_covers": ("propext",),
            "MaskEvidence.path_sound": ("propext",),
            "MaskEvidence.conservative": classical,
            "MaskEvidence.covers_trace": classical,
            "MaskEvidence.no_mask_assumption": classical,
            "MaskEvidence.exposure_detected": classical,
            "MaskEvidence.must_enabled": classical,
        },
        "Entry": {
            "Entry.same_append": classical,
            "Entry.uniform": classical,
            "Entry.psi_entry": classical,
            "Entry.native_entry": classical,
            "Entry.wasm_entry": classical,
        },
        "Replay": {
            "Replay.published_interrupts": classical,
            "Replay.sealed_selection": classical,
            "Replay.live_selection": classical,
            "Replay.providers_exact": classical,
            "Replay.published_selection": classical,
            "Replay.step_exact": classical,
            "Replay.body_exact": classical,
            "Replay.preserves": classical,
            "Replay.published_dependency": classical,
            "Replay.keeps_dependencies": classical,
            "Replay.published_order": classical,
            "Replay.plain_exact": expected,
            "Replay.local_evidence": classical,
            "Replay.published_protocol": classical,
        },
        "WorkerKernels": {
            "Workers.rust_ordered": classical,
            "Workers.compact_ordered": classical,
            "Workers.publication_ordered": classical,
            "Workers.instance_ordered": classical,
            "Workers.instance_deadlock_free": classical,
            "Workers.rust_deadlock_free": classical,
            "Workers.compact_deadlock_free": classical,
        },
        "Refinement": {
            "Refinement.compose": expected,
            "Refinement.lift_path": (),
            "Refinement.preserves": (),
            "Refinement.compiled": classical,
        },
        "Assembly": {
            "Assembly.scope_exact": classical,
            "Assembly.next_agrees": classical,
            "Assembly.all_agree": classical,
            "Assembly.edges_kept": classical,
            "Assembly.coverage": classical,
            "Assembly.deadlock_free": classical,
            "Assembly.compiled": classical,
        },
        "Continuation": {
            "PrivateReplay.reaches_root": classical,
            "PrivateReplay.compiled": classical,
            "Continuation.Aliases.transfer": classical,
            "Continuation.Aliases.no_false_sharing": classical,
            "Continuation.Forward.forward": classical,
            "Continuation.Forward.descends": classical,
            "Continuation.Forward.bounded": classical,
            "Continuation.Homes.mark_sound": ("propext",),
            "Continuation.Homes.selected_sound": classical,
            "Continuation.parents_exact": classical,
            "Continuation.all_whole": classical,
            "Continuation.calls_exact": expected,
            "Continuation.checked_exact": ("propext",),
            "Continuation.leaf_exception": classical,
            "Continuation.worker_not_leaf": expected,
            "Continuation.compiled": classical,
            "Continuation.skip_exact": classical,
            "Continuation.accepts_cover": classical,
            "Continuation.suffix_safe": classical,
        },
        "Holds": {
            "Holds.same_exact": classical,
            "Holds.insert_exact": classical,
            "Holds.merge_exact": classical,
            "Holds.store_after_merge": classical,
            "Holds.path_covered": classical,
            "Holds.no_closed_wait": classical,
            "Holds.published_mixed": classical,
            "Holds.held_acquired": classical,
            "Holds.published_scan": classical,
        },
    }.items():
        report = verify.run(
            [lean, "-DwarningAsError=true", "-o", out / f"{module}.olean", f"{module}.lean"],
            cwd=source, env=env,
        )
        (out / f"{module}.log").write_text(report, encoding="utf-8")
        check_theorems(report, {
            f"Omega.Synchronization.{name}": dependencies
            for name, dependencies in theorems.items()
        })
    print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiScopesTest.lean"],
                     cwd=source, env=env).strip(), flush=True)
    psi_compiler.exercise([lean, "-DwarningAsError=true", "--run", "PsiCompilerKernel.lean"],
                          env, out, compiler)
    print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiCliBuildCheck.lean", "--controls"],
                     cwd=source, env=env).strip(), flush=True)
    psi_compiler.compatibility(lean, env, out, compiler)
    psi.exercise(lean, env, out)
    psi_production.exercise([lean, "-DwarningAsError=true", "--run", "PsiProductionKernel.lean"], env, out)
    psi_nested.exercise([lean, "-DwarningAsError=true", "--run", "PsiNestedKernel.lean"], env, out)
    if compiler is not None:
        psi_portable.exercise([lean, "-DwarningAsError=true", "--run", "PsiPortableKernel.lean"],
                              env, out, compiler)
        print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiGuardCheck.lean",
                          "--test", compiler], cwd=source, env=env).strip(), flush=True)
        print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiGuardInventoryCheck.lean",
                          "--test", compiler], cwd=source, env=env).strip(), flush=True)
        print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiGuardResidualCheck.lean",
                          "--test", compiler], cwd=source, env=env).strip(), flush=True)
        print(verify.run([lean, "-DwarningAsError=true", "--run", "PsiCompilerTargetsCheck.lean",
                          compiler], cwd=source, env=env).strip(), flush=True)
        psi_compiler.target_controls(lean, env, out, compiler)
        psi_guard.exercise(lean, env, out, compiler, check_theorems)
        generated = out / "ProjectedSynchronization.lean"
        generated.write_text(project(compiler), encoding="utf-8")
        report = verify.run([lean, "-DwarningAsError=true", generated.name], cwd=out, env=env)
        check_theorems(report, {
            "beforeMatches": (), "sameMatches": (), "keepMatches": (),
            "holdMatches": expected, "ignoredMatches": expected, "tryMatches": expected,
            "dropMatches": expected, "priorMatches": expected, "insertMatches": expected,
            "combineMatches": expected,
            "targetsMatch": classical, "rowsMatch": classical, "orderMatches": classical,
            "maskJoinMatches": (), "returnMatches": ("propext",), "initialMatches": (),
            "mayMatches": (), "enableMatches": (), "acquisitionMatches": expected, "possibleMatches": expected,
            "rowMatches": classical, "exposureMatches": expected, "disjointMatches": classical,
            "coversMatches": classical, "retentionMatches": classical,
            "wasmStartMatches": (), "wasmAppendMatches": (),
            "psiAppendMatches": (), "nativeAppendMatches": (),
            "psiStartMatches": (), "nativeStartMatches": (),
            "sealMatches": (),
            "bindingAtMatches": (), "captureMatches": (),
            "bindingMatches": (), "providersMatch": ("propext",),
            "protocolMatches": (), "localMatches": (),
            "headerMatches": (), "stepMatches": (), "blockMatches": (), "argMatches": (), "publishableMatches": classical,
            "recordMatches": expected, "containsMatches": classical,
            "readMatches": classical, "observationMatches": classical, "encodingMatches": classical,
            "liveSpanMatches": classical, "entersBodyMatches": classical,
            "chargeMatches": (), "verdictMatches": classical,
            "allowedMatches": (), "rootMatches": (), "selectMatches": (),
            "passesMatches": (), "sendMatches": (),
            "targetMatches": (), "forwardMatches": (),
            "wholeMatches": (), "markMatches": (), "externalMatches": (), "asyncMatches": (),
            "parentMatches": (), "borrowMatches": (), "reentryMatches": (),
            "unitMatches": ("propext",), "callMatches": ("propext",), "leafMatches": (),
            "suffixMatches": (), "skipMatches": (), "mergeMatches": (),
            "rustMatches": ("propext",),
            "compactMatches": expected,
            "acquireMatches": expected, "successMatches": expected, "releaseMatches": expected,
            "unionMatches": expected, "missingMatches": expected,
            "transferMatches": expected, "joinMatches": expected, "pendingMatches": expected,
        })
        negatives(compiler, lean, out, env)
        print("Rust rank and Omega lock, ownership, signal, atomic, replay and admission projections passed with negative controls.", flush=True)
    print("Synchronization proofs and axiom checks passed.", flush=True)
