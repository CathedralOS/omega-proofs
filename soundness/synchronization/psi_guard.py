"""Restricted source projection for the self-host interpreter's raw gates.

The recognizer below is trusted. It checks the dispatch guards and opaque
success continuations, not arbitrary Omega bodies or generated native code.
Lean sees only numeric literals, fixed syntax and abstract residual predicates.
"""
import re

import verify
from . import psi

MODULES = {"PsiRawGuard": {
    "Psi.RawGuard.scan_exact": ("propext", "Quot.sound"),
    **{"Psi.RawGuard." + k: psi.CLASSICAL for k in
       ("ordinary_live", "dispatch_plain", "bounded_ordinary", "sync_refused",
        "resumed_plain", "gate_ordinary", "leaf_plain", "loop_plain")},
}}

STARTUP = "instructions/execution/startup"
LOOP = "instructions/execution/execution"
CODEC, PROGRESS, SYNC, WIRE, EVAL, EXEC, HOST = (
    "psi_wire_codec", "psi_wire_progress", "psi_wire_sync",
    "psi_wire", "psi_wire_eval", "psi_wire_exec", "psi_host",
)


def require(value, where):
    if not value:
        raise ValueError(f"Unsupported raw Psi guard in {where}")


def clean(text):
    # Discard line comments only outside literals. Braces in a literal
    # cannot open or close a guard. No source strings enter Lean.
    return re.sub(r'"(?:\\.|[^"\\])*"|//[^\n]*',
                  lambda m: '""' if m[0].startswith('"') else "", text)


def norm(text):
    return " ".join(text.split())


def machine(text, name, public=True, *, local=False):
    indent = "    " if local else ""
    vis = "public " if public else ""
    pat = rf"^{indent}{vis}machine {name}\([^{{}}]*\{{(.*?)^{indent}\}}"
    found = re.findall(pat, text, re.S | re.M)
    require(len(found) == 1, name)
    body = found[0]
    # Local definitions may follow the expression. They are not alternative
    # top-level branches. Require balanced delimiters at this boundary.
    main = norm(body.split("\n    machine ")[0])
    for l, r in ("{}", "()", "[]"):
        require(main.count(l) == main.count(r), name)
    return main, body


def constants(src):
    def number(file, name, ty):
        found = re.findall(rf"^public const {name}: {ty} = ([0-9]{{1,5}});$",
                           src[file], re.M)
        require(len(found) == 1 and int(found[0]) < 2 ** int(ty[1:]), name)
        return found[0]

    codes = [number(CODEC, "P_OP_" + op, "u8") for op in
             ("LOCK_ACQUIRE", "LOCK_RELEASE", "SIGNAL_COMPLETE", "SIGNAL_WAIT")]
    require(number(CODEC, "P_OP_FSQRT", "u8") == "192" and
            number(CODEC, "WIRE_FSQRT", "u8") == "188", "square root tag")
    require(codes == ["188", "189", "190", "191"], "wire synchronization constants")
    for field, ty, size in (("op_tag", "u8", 4096), ("blk_first_op", "u64", 2048),
                            ("blk_op_count", "u64", 2048), ("machine_first_blk", "u64", 2048),
                            ("machine_blk_count", "u64", 2048)):
        require(src[CODEC].count(f"{field}: [{ty}; {size}];") == 1, field)
    require(number(HOST, "CHK_HOST_OK", "u8") != number(HOST, "CHK_HOST_DENIED", "u8"),
            "provider refusal")
    require(number(CODEC, "PSI_FORMAT_MARKER", "u16") == "321", "format marker")
    require(number(CODEC, "P_OP_FIELD_READ", "u8") == "47" and
            number(CODEC, "P_OP_DEREF_FIELD_READ", "u8") == "168", "layout reads")
    return (*codes[::3], number(CODEC, "PSI_VOCAB_MARKER", "u16"),
            number(SYNC, "VOCABULARY", "u16"),
            *(number(CODEC, "PSI_MAX_" + k, "u64") for k in ("OPS", "BLKS", "MACHINES")))


def bindings(src):
    for dep in (STARTUP, LOOP):
        require(src[WIRE].count(f"use {dep}.omg;") == 1, dep)
    for file, dep, alias in (
        (PROGRESS, SYNC, "sync_wire"), (PROGRESS, CODEC, "wire"), (SYNC, CODEC, "wire"),
        (STARTUP, CODEC, "wire"), (STARTUP, EVAL, "frames"), (LOOP, EXEC, "pw_exe"),
        (WIRE, SYNC, "sync_wire"), (WIRE, EVAL, "pw_evl"), (WIRE, EXEC, "pw_exe"),
        *((f, CODEC, "pw_cod") for f in (WIRE, EVAL, HOST, EXEC, LOOP)),
        *((f, PROGRESS, "progress") for f in (WIRE, EVAL, HOST, EXEC, LOOP, STARTUP)),
    ):
        require(src[file].count(f"use {dep}.omg as {alias};") == 1, alias)

    # Every call to a package-private dispatcher must still occur under
    # one of the guarded entries or a recursive call in its continuation.
    targets = {
        "eval_simple_inner": [(EXEC, "eval_simple_op", 1), (LOOP, "resume_until", 1)],
        "run_host_steps": [(HOST, "psi_run_module_with_host", 1),
                           (HOST, "psi_resume_native_provider_with_host", 1),
                           (HOST, "psi_resume_after_output", 1), (HOST, "psi_resume_after_line", 1),
                           (HOST, "psi_resume_after_byte", 1), (HOST, "run_host_steps", 2)],
    }
    for target, uses in targets.items():
        calls = re.compile(rf"\b{target}\s*\(")
        require(sum(len(calls.findall(text)) for text in src.values())
                == 1 + sum(n for _, _, n in uses), target + " callers")
        for file, name, n in uses:
            _, body = machine(src[file], name, name not in targets)
            require(len(calls.findall(body)) == n, name + " -> " + target)


def predicates(src):
    lo, hi, plain, special, ops, blocks, machines = constants(src)

    def exact(file, name, shape, public=True):
        main, body = machine(src[file], name, public)
        require(main == norm(shape), name)
        return body

    exact(CODEC, "is_sync_op", "tag >= P_OP_LOCK_ACQUIRE && tag <= P_OP_SIGNAL_WAIT")
    valid, _ = machine(src[CODEC], "is_valid_psi_op_tag")
    require(re.fullmatch(r"transition tag \{ (?:[0-9]{1,3} -> true, )+_ -> false \}", valid),
            "wire tag validity")
    codes = [int(x) for x in re.findall(r"(\d+) -> true", valid)]
    require(len(codes) == len(set(codes)) and min(codes) > 0 and max(codes) == 192,
            "valid wire opcode range")
    # Ordinary scalar square root and saved acquisition share a wire
    # number, but the frozen lock row has no scalar result.
    _, decode = machine(src[EVAL], "decode_op_row")
    read, _ = machine(decode, "read_op_tag", False, local=True)
    require(read == norm("""
        let t: |pw_cod|::ReadU8 = |pw_cod|::r_u8(buf);
        transition {
            !t.ok -> false,
            t.val == |pw_cod|::P_OP_FSQRT -> fail_tag(buf),
            t.val == |pw_cod|::WIRE_FSQRT && dst > 0 && |psi|::is_float_type(rty) ->
                validate_op_tag(buf, m, dst, rty, |pw_cod|::P_OP_FSQRT),
            !sync_header && |pw_cod|::is_sync_op(t.val) -> fail_tag(buf),
            _ -> validate_op_tag(buf, m, dst, rty, t.val)
        }"""), "wire opcode disambiguation")
    encode, _ = machine(src[EVAL], "encode_op_row", False)
    require(norm("""let wire_tag: u8 = match tag == |pw_cod|::P_OP_FSQRT {
        true -> |pw_cod|::WIRE_FSQRT, _ -> tag };
        let hdr_ok: bool = h1_ok && |pw_cod|::w_u8(out, wire_tag);""") in encode,
        "internal scalar tag on wire")
    exact(PROGRESS, "live_span",
          "count == 0 || (first > 0 && first <= live && count - 1 <= live - first)", False)
    layout = exact(PROGRESS, "live_layout", """
        module.op_count < |wire|::PSI_MAX_OPS && module.blk_count < |wire|::PSI_MAX_BLKS &&
        module.machine_count < |wire|::PSI_MAX_MACHINES && machines( module, module.machine_count
        ) && block_spans(module, module.blk_count)""")
    for name, first, count, live in (("machines", "machine_first_blk", "machine_blk_count", "blk_count"),
                                     ("block_spans", "blk_first_op", "blk_op_count", "op_count")):
        loop, _ = machine(layout, name, False, local=True)
        require(loop == norm(f"""
            transition {{ slot == 0 -> true,
              !live_span(module.{first}[slot], module.{count}[slot], module.{live}) -> false,
              _ -> {name}(module, slot - 1) }}"""), name)
    vocab = exact(SYNC, "vocabulary", """
        transition { m.op_count >= |wire|::PSI_MAX_OPS -> 0, _ -> scan(m, m.op_count) }""")
    loop, _ = machine(vocab, "scan", False, local=True)
    require(loop == norm("""
        transition { i == 0 -> |wire|::PSI_VOCAB_MARKER,
          |wire|::is_sync_op(m.op_tag[i]) -> VOCABULARY,
          !|wire|::is_valid_psi_op_tag(m.op_tag[i]) -> 0,
          _ -> scan(m, i - 1) }"""), "one-based scan")
    exact(PROGRESS, "ordinary_execution", """
        module.ok && live_layout(module) && |wire|::progress_entry_matches(module) &&
        |sync_wire|::vocabulary(module) == |wire|::PSI_VOCAB_MARKER && reviewed(module)""")
    exact(PROGRESS, "observations_bounded", """
        match { module.op_count >= |wire|::PSI_MAX_OPS || !ordinary_execution(module) -> false,
          !has_observation(module, module.op_count) -> true, _ -> analyze(module, state) }""")
    return f"""
import PsiRawGuard
open Omega.Synchronization
open Omega.Synchronization.Psi.RawGuard

def sourceSync (t : UInt8) := decide (t ≥ {lo}) && decide (t ≤ {hi})
def sourceTag (t : UInt8) (dst : UInt64) (float canonical : Bool) : Option UInt8 :=
  if t = 192 then none
  else if t = 188 ∧ dst > 0 ∧ float then some 192
  else if !canonical && sourceSync t then none else some t

theorem sourceTagExact (t : UInt8) (float : Bool) (h : sourceSync t = true) :
    sourceTag t 0 float true = some t ∧ sourceTag t 0 float false = none ∧
    sourceTag 192 0 float true = none ∧ sourceTag 188 1 true false = some 192 := by
  have ne : t ≠ 192 := by intro bad; subst t; contradiction
  simp [sourceTag, ne, h]

#print axioms sourceTagExact
def sourceSpan (first count live : UInt64) :=
  count == 0 || (decide (first > 0) && decide (first ≤ live) && decide (count - 1 ≤ live - first))
def sourceSpans (t : Table) (live : UInt64) : Nat → Bool
  | 0 => true
  | n+1 => if !sourceSpan (t.first (n+1)) (t.count (n+1)) live then false
           else sourceSpans t live n
def sourceScan (m : Module) : Nat → UInt16
  | 0 => {plain}
  | n+1 => if sourceSync (m.tag (n+1)) then {special}
           else if !m.valid (m.tag (n+1)) then 0 else sourceScan m n
def sourceOrdinary (m : Module) :=
  let layout := decide (m.ops < {ops}) && decide (m.blocks < {blocks}) &&
    decide (m.machines < {machines}) && sourceSpans m.machine m.blocks m.machines.toNat &&
    sourceSpans m.block m.ops m.blocks.toNat
  let marker := if m.ops ≥ {ops} then 0 else sourceScan m m.ops.toNat
  m.ok && layout && m.entryMatches && marker == {plain}
def sourceBounded (m : Module) (observes analyze : Bool) :=
  if decide (m.ops ≥ {ops}) || !sourceOrdinary m then false
  else if !observes then true else analyze
theorem scanMatches (m : Module) (n : Nat) : sourceScan m n = scan m n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sourceScan, scan, ih]; rfl
theorem spansMatch (t : Table) (live : UInt64) (n : Nat) :
    sourceSpans t live n = spans t live n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sourceSpans, spans, ih]; rfl
theorem ordinaryMatches : sourceOrdinary = ordinary := by
  funext m
  simp only [sourceOrdinary, ordinary, liveLayout, vocabulary, scanMatches, spansMatch]
theorem boundedMatches : sourceBounded = bounded := by
  funext m observes analyze
  simp only [sourceBounded, bounded, ordinaryMatches]
-- Normal forms of the successful paths checked by sites(). Other
-- side conditions are abstracted by p, never required to be false.
def sourceGate (m : Module) (p build obs analysis : Bool) (i : Nat) (g : Gate) :=
  match g with
  | .launch => p && sourceBounded m obs analysis
  | .untilHost => !build && sourceOrdinary m
  | .buildStep => (build && m.ok) && sourceOrdinary m
  | .resume => p && sourceOrdinary m
  | .provider | .indexed =>
    p && decide (i > 0) && decide (i ≤ m.ops.toNat) && sourceOrdinary m
  | .leaf => !(i == 0 || decide (i > m.ops.toNat) || !sourceOrdinary m)
theorem sourceGuarded (m : Module) (p build obs analysis : Bool) (i : Nat) (g : Gate)
    (ran : sourceGate m p build obs analysis i g = true) : ordinary m = true := by
  apply gate_ordinary (p := p) (build := build) (obs := obs) (analysis := analysis) (i := i) (g := g)
  cases g <;> simpa only [sourceGate, gate, ordinaryMatches, boundedMatches] using ran
-- Every possible entry supply must pass the observation guard, even
-- when its argument checks and frame allocation are assumed to succeed.
def sourceStartup (m : Module) (hasEntry admitted observes analyze frame : Bool) :=
  if !m.ok || !hasEntry || !admitted then false
  else if !sourceBounded m observes analyze then false else frame
theorem sourceStartupGuarded (m : Module) (hasEntry admitted observes analyze frame : Bool)
    (ready : sourceStartup m hasEntry admitted observes analyze frame = true) :
    ordinary m = true := by
  unfold sourceStartup at ready
  rw [boundedMatches] at ready
  by_cases ok : bounded m observes analyze = true
  · exact bounded_ordinary ok
  simp [ok] at ready
#print axioms sourceStartupGuarded
def sourceResume (m : Module) (build : Bool) (mode : Mode) (obs analysis : Bool) :=
  let accepted := match mode with
    | .buildRequests => build && m.ok
    | _ => !build
  accepted && sourceBounded m obs analysis
def sourceFetch (m : Module) (slot pc : Nat) : Option Nat :=
  if 0 < slot ∧ slot ≤ m.blocks.toNat ∧ slot < {blocks} ∧ pc ≤ (m.block.count slot).toNat then
    let first := (m.block.first slot).toNat
    if pc < (m.block.count slot).toNat ∧ first < {ops} ∧ pc < {ops} - first
    then some (first + pc) else none
  else none
theorem sourceLoopPlain (m : Module) (build : Bool) (mode : Mode) (slot pc index : Nat)
    (obs analysis : Bool) (ran : sourceResume m build mode obs analysis = true) (fetched : sourceFetch m slot pc = some index) :
    index < 4096 ∧ plain m index := by
  unfold sourceResume at ran
  rw [boundedMatches] at ran
  have checked := (Bool.and_eq_true _ _).mp ran
  exact loop_plain (build := build) (mode := mode) (slot := slot) (pc := pc)
    ((Bool.and_eq_true _ _).mpr ⟨checked.1, bounded_ordinary checked.2⟩) fetched
#print axioms sourceLoopPlain
#print axioms sourceGuarded
#print axioms ordinaryMatches
#print axioms boundedMatches
"""


# Match complete outer dispatch expressions. The hole $ is one balanced
# success arm only, never a prelude, a guard or a refusal continuation.
def shape(body, required):
    pattern = norm(required)
    if "$" not in pattern:
        return body == pattern
    before, after = pattern.split("$")
    if not body.startswith(before) or not body.endswith(after):
        return False
    branch = body[len(before):len(body)-len(after)]
    if not branch.startswith("{") or not branch.endswith("}"):
        return False
    depth = 0
    for token in branch[:-1]:
        depth += (token == "{") - (token == "}")
        if depth <= 0:
            return False
    return depth == 1


def sites(src):
    checked = []

    def site(file, name, pattern, public=True, owner=None):
        text = src[file] if owner is None else owner
        body, raw = machine(text, name, public, local=owner is not None)
        require(shape(body, pattern), name)
        # Deleting/negating the guard or dispatch must fail for every site.
        gate = next((g for g in ("|progress|::ordinary_execution", "|progress|::observations_bounded",
                                "pending_provider_request", "transition ", "match ", "(")
                     if g in pattern), None)
        require(gate and not shape(body.replace(gate, "true || ", 1), pattern), name + " control")
        if public:
            checked.append((file, name))
        return raw

    fault = """|pw_cod|::PsiExecResult {
        outcome: |pw_cod|::PSI_OUTCOME_FAULTED, exit_code: 0, steps_used: 0 }"""
    site(STARTUP, "start_with_program", """
        state.frame_depth = 0; |wire|::reset_shapes(state, 0);
        |wire|::reset_act_pool(@mutable state.act_pool);
        state.work_budget = budget; state.steps = 0; state.pending_native_provider_step = 0;
        state.retained_provider_home_count = 0;
        let admitted: bool = match entry {
          Entry::Host -> true,
          Entry::BuildPlanToken { ticket } -> !program.build_invocation && ticket != 0,
          _ -> !program.build_invocation };
        transition {
          !program.ok || program.entry_machine_id == 0 || !admitted -> Start::InvalidEntry,
          !|progress|::observations_bounded(program, state) -> Start::UnprovedProgress,
          _ -> {
            let slot: u64 = |wire|::find_machine_slot(program, program.entry_machine_id);
            transition slot > 0 && slot < |wire|::PSI_MAX_MACHINES {
              true -> start_frame(program, entry, slot, state), _ -> Start::InvalidEntry } } }""")
    site(WIRE, "run_psi_module", """
        transition |startup|::start_with_program(m, |startup|::Entry::Application, budget, st) {
        |startup|::Start::Ready -> {
            let completed: |pw_cod|::PsiHostStep = |execution|::resume(m, st, |execution|::Mode::Application);
            |pw_cod|::PsiExecResult {
                outcome: completed.status, exit_code: completed.exit_code, steps_used: st.steps } },
        _ -> """ + fault + " }")
    site(WIRE, "run_psi_module_with_env", """
        transition m.ok && |pw_cod|::psi_env_supports_module(m, env) {
        true -> run_psi_module(m, budget, st), _ -> """ + fault + " }")
    act = site(WIRE, "psi_act_step", """
        transition act_id > 0 && act_id <= pool.count && act_id < 8 {
        true -> chk_step(pool, act_id, step_tag, m, budget, st), _ -> """ + fault + " }")
    check, _ = machine(act, "chk_step", False, local=True)
    run, _ = machine(act, "run_step", False, local=True)
    require(check.endswith(norm("""
        transition st_ok && tag_ok { true -> run_step(pool, act_id, m, budget, st),
        _ -> """ + fault + " }")) and
            run.startswith("let res: |pw_cod|::PsiExecResult = run_psi_module(m, budget, st);"),
            "activation launch")
    build = site(WIRE, "run_psi_build_module", """
        |pw_cod|::reset_build_plan_host(host, ticket);
        let entry: |startup|::Entry = |startup|::Entry::BuildPlanToken { ticket: ticket };
        transition |startup|::start_with_program(m, entry, budget, st) {
          |startup|::Start::Ready -> serve(m, budget, st, host),
          |startup|::Start::UnprovedProgress -> fail_start(host, |chk|::CHK_PRIVATE_PROGRESS_UNPROVED),
          |startup|::Start::InvalidEntry -> fail_start(host, |chk|::CHK_BUILD_EVAL_TICKET) }""")
    require(machine(build, "serve", False, local=True)[0].startswith(
        "let event: |pw_cod|::PsiHostStep = |execution|::resume(m, st, |execution|::Mode::BuildPlan);"),
        "Build execution")
    require(machine(build, "fail_start", False, local=True)[0] ==
            norm("host.err_code = reason; host.ok = false; " + fault), "Build refusal")
    site(WIRE, "psi_exec_step_or_host", "|execution|::resume(m, st, |execution|::Mode::Host)")
    site(WIRE, "psi_exec_until_host", "|execution|::resume_until(m, st, |execution|::Mode::Host, additional)")
    site(WIRE, "psi_exec_step_for_build", "|execution|::resume(m, st, |execution|::Mode::BuildRequests)")
    site(WIRE, "psi_exec_init_host", """
        let entry: |startup|::Entry = match has_ram {
          true -> |startup|::Entry::EntryRam { slot: ram_slot, position: ram_pos, value: ram_val },
          _ -> |startup|::Entry::Host };
        transition |startup|::start_with_program(m, entry, budget, st) {
          |startup|::Start::Ready -> true, _ -> false }""")
    require("public data Mode [copy] { case Application; case Host; case BuildRequests; case BuildPlan; }"
            in norm(src[LOOP]), "execution modes")
    site(LOOP, "resume", "resume_until(m, st, mode, 0)")
    loop = site(LOOP, "resume_until", """
        let accepted: bool = match mode {
          Mode::BuildRequests -> m.build_invocation && m.ok, _ -> !m.build_invocation };
        let budget: u64 = match {
          mode in Mode::Host && additional < 18446744073709551615u64 -> additional + 1,
          mode in Mode::Host -> additional, _ -> st.work_budget };
        transition accepted && |progress|::observations_bounded(m, st) {
          true -> resume_operations(m, st, mode, budget),
          _ -> stopped(|pw_cod|::PSI_OUTCOME_FAULTED, 0) }""")
    site(LOOP, "resume_operations", """
        let used: u64 = st.steps;
        transition {
          st.frame_depth == 0 || st.frame_depth > |pw_cod|::PSI_MAX_FRAMES -> stopped(|pw_cod|::PSI_OUTCOME_FAULTED, 0),
          remaining == 0 || used >= st.work_budget || used >= 18446744073709551615u64 -> stopped(|pw_cod|::PSI_OUTCOME_PAUSED, 0),
          _ -> { let result_step: |pw_cod|::PsiHostStep = run_step(m, st, mode, used);
            transition result_step.status == 0 && (mode in Mode::Application || mode in Mode::BuildPlan || (mode in Mode::Host && remaining > 1)) {
              true -> resume_operations(m, st, mode, remaining - 1), _ -> result_step } } }""", False, loop)
    require(machine(loop, "stopped", False, local=True)[0] ==
            "|pw_cod|::PsiHostStep { status: status, exit_code: 0, frame: frame, oidx: 0, cid: 0 }",
            "shared dispatch refusal")
    site(LOOP, "run_step", """
        st.steps = cur_steps + 1; let f: u64 = st.frame_depth - 1;
        let bslot: u64 = st.frame_blk[f]; let pc: u64 = st.frame_pc[f];
        let step: |pw_cod|::PsiHostStep = match bslot > 0 && bslot <= m.blk_count &&
        bslot < |pw_cod|::PSI_MAX_BLKS && pc <= m.blk_op_count[bslot] {
        true -> dispatch_block(m, st, mode, f, bslot, pc),
        _ -> |pw_cod|::PsiHostStep { status: |pw_cod|::PSI_OUTCOME_FAULTED,
        exit_code: 0, frame: f, oidx: 0, cid: 0 } };
        match {
          step.status == |pw_cod|::PSI_STEP_NATIVE_PROVIDER && st.pending_native_provider_step != 0 -> {
            st.steps = cur_steps; },
          step.status == |pw_cod|::PSI_STEP_NATIVE_PROVIDER -> { st.pending_native_provider_step = st.steps; },
          step.status == |pw_cod|::PSI_STEP_BUILD_REQUEST -> { st.steps = cur_steps; },
          _ -> { } }; step""", False, loop)
    site(LOOP, "dispatch_block", """
        let ocnt: u64 = m.blk_op_count[bslot]; let fop: u64 = m.blk_first_op[bslot];
        transition pc < ocnt && fop < |pw_cod|::PSI_MAX_OPS && pc < |pw_cod|::PSI_MAX_OPS - fop {
          true -> maybe_host(m, st, mode, f, fop + pc),
          _ -> { transition pc >= ocnt { true -> completed(f, run_term(m, st, f, bslot)),
          _ -> stopped(|pw_cod|::PSI_OUTCOME_FAULTED, f) } } }""", False, loop)
    site(LOOP, "do_simple", """
        transition |pw_exe|::eval_simple_inner(m, st, f, oidx) {
          true -> |pw_cod|::StepRes { status: 0, exit_code: 0 },
          _ -> |pw_cod|::StepRes { status: |pw_cod|::PSI_OUTCOME_FAULTED, exit_code: 0 } }""", False, loop)
    for helper, occurrences in (("resume_operations", 3), ("run_step", 2),
                                ("dispatch_block", 2), ("maybe_host", 2)):
        require(len(re.findall(rf"\b{helper}\s*\(", loop)) == occurrences, helper + " callers")
    direct = "oidx > 0 && oidx <= m.op_count && |progress|::ordinary_execution(m)"
    for name, args, helper, refused in (
            ("psi_host_read_arg", "(m, st, f, oidx, arg_idx)", "do_rd", "0"),
            ("psi_host_write_ret", "(m, st, f, oidx, rval)", "do_wr", "{ }")):
        site(WIRE, name, "|pw_evl|::" + name + args)
        site(EVAL, name, f"""
            transition f < |pw_cod|::PSI_MAX_FRAMES && oidx < |pw_cod|::PSI_MAX_OPS && {direct} {{
            true -> {helper}{args}, _ -> {refused} }}""")
    site(EVAL, "exec_build_host_call", """
        let cid: u64 = m.op_arg0[oidx]; let first_ca: u64 = m.op_arg1[oidx];
        let cnt: u64 = m.op_imm[oidx]; let dst: u64 = m.op_dst[oidx];
        let got_ticket: u64 = read_host_arg(m, st, f, first_ca, cnt, 0);
        let a1: u64 = read_host_arg(m, st, f, first_ca, cnt, 1);
        let a2: u64 = read_host_arg(m, st, f, first_ca, cnt, 2);
        let tag: u8 = m.op_tag[oidx];
        let call: bool = tag == |pw_cod|::P_OP_CALL || tag == |pw_cod|::P_OP_CALL_UNIT || tag == |pw_cod|::P_OP_BOUND_CALL;
        transition """ + direct + """ && call && cnt >= 1 && host.activation_ticket != 0 && got_ticket == host.activation_ticket {
        true -> dispatch_host(st, f, dst, cid, a1, a2, host),
        _ -> fail_host(host, |chk|::CHK_BUILD_EVAL_TICKET) }""")
    site(EXEC, "eval_simple_op", """
        transition { oidx == 0 || oidx > m.op_count || !|progress|::ordinary_execution(m) -> false,
        |sync_report|::saved_tag(m.op_tag[oidx], m.op_imm[oidx]) != 0 -> false,
        _ -> eval_simple_inner(m, st, f, oidx) }""")
    site(EXEC, "eval_simple_inner", """
        let tag: u8 = m.op_tag[oidx]; let rty: u16 = m.op_res_ty[oidx]; let dst: u64 = m.op_dst[oidx];
        let a0: u64 = m.op_arg0[oidx]; let a1: u64 = m.op_arg1[oidx]; let imm: u64 = m.op_imm[oidx];
        let v0: u64 = |pw_cod|::get_val(st, f, a0); let v1: u64 = |pw_cod|::get_val(st, f, a1);
        let v2: u64 = |pw_cod|::get_val(st, f, imm); let pv: u64 = |pw_evl|::get_place(st, f, a0);
        transition {
        m.native_code_layout_count > 0 && m.code_layout_field[oidx] == 1 && tag == |pw_cod|::P_OP_FIELD_READ -> read_layout_field(m, st, f, dst, pv, imm),
        m.native_code_layout_count > 0 && m.code_layout_field[oidx] == 2 && tag == |pw_cod|::P_OP_DEREF_FIELD_READ -> $,
        |pw_cod|::is_sync_op(tag) -> false,
        tag <= 95 -> eval_lo(m, st, f, tag, rty, dst, a0, a1, imm, v0, v1, v2, pv),
        _ -> eval_hi(m, st, f, tag, rty, dst, a0, a1, imm, v0, v1, v2, pv) }""", False)

    pending = "pending_provider_request(module, state, request, request_step)"
    request = pending + " && request.frame < |pw_cod|::PSI_MAX_FRAMES && request.oidx < |pw_cod|::PSI_MAX_OPS"
    site(HOST, "pending_provider_request", """
        let frame_index: u64 = request.frame; let operation_index: u64 = request.oidx;
        transition request.status == |pw_cod|::PSI_STEP_NATIVE_PROVIDER && !module.build_invocation &&
        module.has_native_provider_calls && request_step != 0 && request_step == state.steps &&
        request_step == state.pending_native_provider_step && frame_index < |pw_cod|::PSI_MAX_FRAMES &&
        state.frame_depth == frame_index + 1 && operation_index > 0 && operation_index <= module.op_count &&
        operation_index < |pw_cod|::PSI_MAX_OPS && |progress|::ordinary_execution(module) {
        true -> $, _ -> false }""", False)
    site(HOST, "complete_native_provider_result",
         "transition " + request + " { true -> $, _ -> CHK_HOST_DENIED }")
    site(HOST, "pending_native_provider_signature", """
        mutable absent: PendingNativeProviderSignature;
        transition request.cid > 0 && request.cid <= 32 && request.oidx < |pw_cod|::PSI_MAX_OPS &&
        """ + pending + " { true -> $, _ -> absent }")
    site(HOST, "read_native_provider_argument", """
        let refused: ProviderArgument = ProviderArgument { status: CHK_HOST_DENIED, guest_address: 0 };
        transition """ + request + """ && byte_count > 0 && byte_count <= |pw_cod|::PSI_MAX_MEM {
        true -> $, _ -> refused }""")
    site(HOST, "retain_native_provider_argument", """
        mutable unused_staging: [u8; 1];
        let argument: ProviderArgument = read_native_provider_argument(
        module, state, request, request_step, argument_index, PROVIDER_ARGUMENT_BORROW,
        byte_count, @mutable unused_staging[..] );
        let home_count: u64 = state.retained_provider_home_count;
        transition { argument.status != CHK_HOST_OK -> argument,
        provider_instance == 0 || occurrence == 0 || find_retained_provider_home(state, provider_instance, occurrence, argument.guest_address, 0) < |pw_cod|::PSI_MAX_RETAINED_PROVIDER_HOMES ->
        ProviderArgument { status: CHK_HOST_DENIED, guest_address: 0 },
        home_count >= |pw_cod|::PSI_MAX_RETAINED_PROVIDER_HOMES -> ProviderArgument { status: CHK_HOST_LIMIT, guest_address: 0 },
        _ -> $ }""")
    host_fault = "PsiHostRunResult { outcome: |psi_wire|::PSI_OUTCOME_FAULTED, exit_code: 0, "
    site(HOST, "psi_run_module_with_host", """
        mutable ram_slot: u64 = 0;
        let ram_rc: u8 = match { !|progress|::ordinary_execution(m) -> CHK_HOST_DENIED,
        cfg.has_entry_ram -> |pmem|::psi_mem_seed_entry_ram(mem, cfg.entry_ram_size, cfg.entry_ram_pos, cfg.entry_ram_val, @mutable ram_slot),
        _ -> CHK_HOST_OK };
        transition ram_rc != CHK_HOST_OK { true -> """ + host_fault + """
        steps_used: 0, host_calls: 0, host_err: ram_rc, entry_ram_slot: 0, exited_via_host: false },
        _ -> boot_and_run(m, cfg, ram_slot, st, mem, env) }""")
    resume_fault = host_fault + "steps_used: state.steps, host_calls: previous.host_calls, host_err: "
    tail = ", entry_ram_slot: previous.entry_ram_slot, exited_via_host: false } }"
    site(HOST, "psi_resume_native_provider_with_host", """
        let matching_suspension: bool = previous.host_err == CHK_HOST_NATIVE_PROVIDER_UNAVAILABLE && previous.steps_used == state.steps;
        let status: u8 = match matching_suspension {
        true -> complete_native_provider_result(module, state, request, previous.steps_used, result_bytes),
        _ -> CHK_HOST_DENIED };
        let answered_calls: u64 = match previous.host_calls < 1000000000 {
        true -> previous.host_calls + 1, _ -> previous.host_calls };
        let remaining_steps: u64 = match state.steps <= state.work_budget {
        true -> state.work_budget - state.steps, _ -> 0 } ;
        transition status == CHK_HOST_OK {
        true -> run_host_steps(module, previous.entry_ram_slot, answered_calls, remaining_steps, state, memory, environment),
        _ -> """ + resume_fault + "status" + tail)
    site(HOST, "psi_resume_after_byte", """
        transition previous.outcome == |psi_wire|::PSI_OUTCOME_PAUSED && previous.host_err == CHK_HOST_OK &&
        input_pending(environment) && host_has_cap( environment, HOST_CAP_STDIN ) &&
        previous.steps_used == state.steps && state.steps <= state.work_budget && tag <= 2 &&
        (tag == 1 || value == 0) && |progress|::ordinary_execution(module) {
        true -> $, _ -> """ + resume_fault + "CHK_HOST_DENIED" + tail)
    site(HOST, "psi_resume_after_line", """
        let slot: u64 = environment.pending_line_result; let capacity: u64 = environment.line_capacity;
        let valid: bool = match tag { 1 -> count > 0 && count <= capacity, 2 -> count < capacity,
        3 -> count == capacity, 4 -> count < capacity, _ -> false };
        transition previous.outcome == |psi_wire|::PSI_OUTCOME_PAUSED && previous.host_err == CHK_HOST_OK &&
        line_pending(environment) && valid && host_has_cap( environment, HOST_CAP_STDIN ) &&
        previous.steps_used == state.steps && state.steps <= state.work_budget &&
        slot <= |pw_cod|::PSI_MAX_MEM - 16 && |progress|::ordinary_execution(module) {
        true -> $, _ -> """ + resume_fault + "CHK_HOST_DENIED" + tail)
    site(HOST, "psi_resume_after_output", """
        transition previous.outcome == |psi_wire|::PSI_OUTCOME_PAUSED && previous.host_err == CHK_HOST_OK &&
        output_pending(environment) && previous.steps_used == state.steps &&
        state.steps <= state.work_budget && |progress|::ordinary_execution(module) {
        true -> $, _ -> """ + resume_fault + "CHK_HOST_DENIED" + tail)
    _, batch = machine(src[HOST], "psi_host_run_batch_inputs")
    one, _ = machine(batch, "run_one_case", False, local=True)
    require(one.startswith(norm("""
        reset_psi_host_env(env, cap_mask); |pmem|::reset_psi_mem_arena(mem);
        let _seed_rc: u8 = host_console_seed_stdin(env, stdin_line);
        let res: PsiHostRunResult = psi_run_module_with_host(m, cfg, st, mem, env);""")),
            "batch entry")
    checked.append((HOST, "psi_host_run_batch_inputs"))
    return checked


def decoder(src):
    def match(text, name, pattern, *, public=False, local=True):
        main, raw = machine(text, name, public, local=local)
        require(main == norm(pattern), name)
        return raw

    read = match(src[CODEC], "r_u16", """
        transition buf.len <= PSI_MAX_BYTES && buf.pos <= buf.len {
        true -> check_rem(buf), _ -> fail_r(buf) }""", public=True, local=False)
    match(read, "check_rem", """
        transition buf.len - buf.pos >= 2 && buf.pos <= 131070 {
        true -> do_r(buf), _ -> fail_r(buf) }""")
    match(read, "do_r", """
        let p: u64 = buf.pos; let b0: u16 = buf.bytes[p] as u16;
        let b1: u16 = buf.bytes[p + 1] as u16;
        buf.pos = p + 2; ReadU16 { ok: true, val: b0 | (b1 << 8) }""")
    match(read, "fail_r", """
        buf.err_code = PSI_ERR_TRUNCATED; buf.ok = false; ReadU16 { ok: false, val: 0 }""")
    match(src[WIRE], "decode_psi_module", """
        transition decode_psi_module_core(buf, max_input_bytes, out) {
        true -> verify_eof(buf, out), _ -> false }""", public=True, local=False)
    core = match(src[WIRE], "decode_psi_module_core", """
        |pw_cod|::reset_psi_module(out); buf.pos = 0;
        buf.err_code = |pw_cod|::PSI_ERR_NONE; buf.ok = false;
        transition {
        buf.len > max_input_bytes || buf.len > |pw_cod|::PSI_MAX_BYTES -> fail_d(buf, out, |pw_cod|::PSI_ERR_LIMIT),
        buf.len < 12 -> fail_d(buf, out, |pw_cod|::PSI_ERR_TRUNCATED),
        _ -> check_magic(buf, out) }""", local=False)
    match(core, "fail_d", """
        buf.err_code = code; buf.ok = false; out.err_code = code; out.ok = false; false""")
    match(core, "check_magic", """
        let m0: bool = buf.bytes[0] == 80 && buf.bytes[1] == 83 && buf.bytes[2] == 73 && buf.bytes[3] == 84;
        transition m0 { true -> check_magic_hi(buf, out), _ -> fail_d(buf, out, |pw_cod|::PSI_ERR_MAGIC) }""")
    match(core, "check_magic_hi", """
        let m1: bool = buf.bytes[4] == 69 && buf.bytes[5] == 82 && buf.bytes[6] == 77 && buf.bytes[7] == 0;
        buf.pos = 8; transition m1 { true -> check_markers(buf, out), _ -> fail_d(buf, out, |pw_cod|::PSI_ERR_MAGIC) }""")
    match(core, "check_markers", """
        let fmt: |pw_cod|::ReadU16 = |pw_cod|::r_u16(buf);
        let voc: |pw_cod|::ReadU16 = |pw_cod|::r_u16(buf);
        transition fmt.ok && voc.ok && fmt.val == |pw_cod|::PSI_FORMAT_MARKER &&
        (voc.val == |pw_cod|::PSI_VOCAB_MARKER || voc.val == |sync_wire|::VOCABULARY) {
        true -> { transition {
            !read_entry(buf, out) -> false,
            voc.val != |sync_wire|::vocabulary(out) -> fail_d(buf, out, |pw_cod|::PSI_ERR_VERSION),
            !|sync_wire|::supported(out) -> fail_d(buf, out, |pw_cod|::PSI_ERR_UNCHECKED),
            _ -> true } },
        _ -> fail_d(buf, out, |pw_cod|::PSI_ERR_VERSION) }""")


# Module construction, inspection and frame storage operations without
# guest dispatch. An added, duplicated or moved public API needs a review.
NON_DISPATCH = {
    WIRE: """publication_error prepare_execution encode_psi_module decode_psi_module encode_psi_with_summary load_psi_interface_summary
             append_checked_ir_to_psi psi_env_supports_module reset_psi_module""",
    CODEC: """reset_psi_module progress_entry_matches find_machine_slot find_block_slot measure_frame
              is_boundary_stub_m type_byte_size_m lookup_big_place_size psi_env_supports_module""",
    EVAL: "append_checked_ir_to_psi encode_blk_row decode_op_row reserve_frame copy_call_params",
    EXEC: "decode_blk_row",
    PROGRESS: "live_layout ordinary_execution observations_bounded",
    SYNC: "vocabulary closed supported admission_request",
    "execution_layouts": "declaration_sizes boundary_stub place_size resolve",
    "psi_wire_parity_test": "reset_clean",
}


def inventory(src, dispatch):
    expected = dispatch + [(file, name) for file, names in NON_DISPATCH.items() for name in names.split()]
    found = []
    for file, text in src.items():
        for name, signature in re.findall(r"\bpublic\s+machine\s+(\w+)([^{]*)\{", text):
            if re.search(r"\bPsiModule\b", signature):
                found.append((file, name))
    require(sorted(found) == sorted(expected), f"public PsiModule inventory {set(found) ^ set(expected)}")
    return len(found)


def exercise(lean, env, out, compiler, check_theorems):
    root = compiler / "source/subsystems/interpreter"
    src = {str(p.relative_to(root).with_suffix("")): clean(p.read_text(encoding="utf-8"))
           for p in root.rglob("*.omg")}
    bindings(src)
    decoder(src)
    dispatch = sites(src)
    n = inventory(src, dispatch)
    try:
        inventory({**src, "extra": "public machine bypass(m: @|pw_cod|::PsiModule) -> bool { true }"},
                  dispatch)
    except ValueError:
        pass
    else:
        raise RuntimeError("An unclassified public raw Psi route was accepted")
    generated = out / "ProjectedRawGuard.lean"
    generated.write_text(predicates(src), encoding="utf-8")
    report = verify.run([lean, "-DwarningAsError=true", generated.name], cwd=out, env=env)
    check_theorems(report, {"sourceTagExact": ("propext", "Quot.sound")})
    check_theorems(report, {name: psi.CLASSICAL for name in
                            ("ordinaryMatches", "boundedMatches", "sourceGuarded",
                             "sourceStartupGuarded", "sourceLoopPlain")})
    for file, guard in (
        (STARTUP, "!|progress|::observations_bounded(program, state)"),
        (LOOP, "accepted && |progress|::observations_bounded(m, st)"),
        (LOOP, "bslot <= m.blk_count"),
        (LOOP, "pc <= m.blk_op_count[bslot]"),
        (LOOP, "pc < ocnt"),
        (LOOP, "pc < |pw_cod|::PSI_MAX_OPS - fop"),
        (CODEC, "tag <= P_OP_SIGNAL_WAIT"),
        (EVAL, "t.val == |pw_cod|::P_OP_FSQRT"),
        (EVAL, "dst > 0 && |psi|::is_float_type(rty)"),
        (WIRE, "buf.bytes[3] == 84"),
        (WIRE, "buf.bytes[7] == 0"),
        (WIRE, "voc.val != |sync_wire|::vocabulary(out)"),
        (PROGRESS, "count - 1 <= live - first"),
        (PROGRESS, "&& live_layout(module)"),
        (PROGRESS, "&& reviewed(module)"),
        (PROGRESS, "|| !ordinary_execution(module)"),
        (SYNC, "scan(m, m.op_count)"),
        (SYNC, "|wire|::is_sync_op(m.op_tag[i])"),
        (SYNC, "!|wire|::is_valid_psi_op_tag(m.op_tag[i])"),
    ):
        try:
            altered = {**src, file: src[file].replace(guard, "true", 1)}
            if file in (STARTUP, LOOP):
                sites(altered)
            else:
                decoder(altered)
                predicates(altered)
        except ValueError:
            continue
        raise RuntimeError(f"Raw guard mutation escaped: {guard}")
    print(f"Raw Psi guard projection, {n} public module APIs ({len(dispatch)} dispatch) and negative controls passed.", flush=True)
