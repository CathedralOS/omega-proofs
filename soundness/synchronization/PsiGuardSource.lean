import PsiRawGuard

namespace Omega.Synchronization.Psi.GuardSource
open RawGuard

/- A closed fragment of the self-host sources. No generated Lean code.
   Files are read as data, including all declaration boundaries. -/
structure Sources where
  codec : String
  syncWire : String
  progress : String
  startup : String
  execution : String

abbrev Tokens := List String

-- No literals with embedded delimiters or block comments in this grammar.
-- Adjacent punctuation is distinguished from operators split by whitespace.
def lex (text : String) : Option Tokens := do
  let mut acc : Tokens := []
  let text := if text.contains '\r' then text.replace "\r\n" "\n" else text
  guard (!text.contains '\r')
  for line in text.splitOn "\n" do
    let code := (line.splitOn "//").headD ""
    let mut word := ""
    let mut adjacent := false
    for c in code.toList do
      if c.isAlphanum || c == '_' then
        word := word.push c
        adjacent := false
      else
        if !word.isEmpty then
          acc := word :: acc
          word := ""
        if c == ' ' || c == '\t' then
          adjacent := false
        else
          guard ("!&()*+,-./:;<=>@[]{}|~".toList.contains c)
          let pair := (acc.headD "").push c
          if adjacent && ["/*", "*/"].contains pair then failure
          if adjacent && ["!=", "==", "&&", "||", "->", "<<", ">>", "<=", ">=", "::", ".."].contains pair then
            acc := pair :: acc.drop 1
            adjacent := false
          else
            acc := String.singleton c :: acc
            adjacent := true
    if !word.isEmpty then acc := word :: acc
  return acc.reverse

structure Scope where
  imports : List Tokens := []
  declarations : List (String × Tokens) := []

private def add (s : Scope) (row : Tokens) : Option Scope := do
  if row.head? == some "use" then
    guard (row.getLast? == some ";" && s.declarations.isEmpty)
    return { s with imports := row :: s.imports }
  let visible := if row.head? == some "public" then row.drop 1 else row
  let kind :: name :: rest := visible | failure
  guard (["const", "machine", "data"].contains kind)
  guard (name.toList.all fun c => c.isAlphanum || c == '_')
  guard (if kind == "const" then row.getLast? == some ";" else row.getLast? == some "}")
  guard (kind != "machine" || rest.head? == some "(")
  guard (!(s.declarations.any (·.1 == name)))
  return { s with declarations := (name, row) :: s.declarations }

-- Split only at top level. A use path may itself contain {package}.
-- Unexpected trailing statements or unmatched delimiters are failures.
def parseScope (tokens : Tokens) : Option Scope := do
  let mut scope : Scope := {}
  let mut row : Tokens := []
  let mut stack : Tokens := []
  let mut importing := false
  for t in tokens do
    if row.isEmpty then importing := t == "use"
    row := t :: row
    match t with
    | "{" => stack := "}" :: stack
    | "(" => stack := ")" :: stack
    | "[" => stack := "]" :: stack
    | "}" | ")" | "]" =>
      guard (stack.head? == some t)
      stack := stack.drop 1
    | _ => pure ()
    if stack.isEmpty && (t == ";" || (!importing && t == "}")) then
      scope ← add scope row.reverse
      row := []
  guard (row.isEmpty && stack.isEmpty)
  return scope

private def row (s : Scope) (name : String) : Option Tokens :=
  s.declarations.lookup name

private def exactRow (s : Scope) (name text : String) : Option Unit := do
  let actual ← row s name
  guard (actual == (← lex text))

private def uses (s : Scope) (text : String) : Option Unit := do
  let expected ← lex text
  guard (s.imports.reverse.flatten == expected)

-- Compare the full signature and outer expression. Remaining declarations
-- are required to be local machines, never alternative outer statements.
private def outer (s : Scope) (name text : String) : Option Scope := do
  let actual ← row s name
  let (head, body) := actual.dropLast.span (· != "{")
  let (expr, locals) := body.span (· != "machine")
  guard (head ++ expr == (← lex text))
  let children ← parseScope locals
  guard (children.imports.isEmpty && children.declarations.all fun p =>
    p.2.head? == some "machine")
  return children

private def constant (s : Scope) (name ty : String) : Option Nat := do
  let ["public", "const", id, ":", t, "=", literal, ";"] ← row s name | failure
  let n ← literal.toNat?
  guard (id == name && t == ty && literal == toString n)
  return n

private def opTable (s : Scope) : Option (List UInt8) := do
  let tokens ← row s "is_valid_psi_op_tag"
  let header ← lex "public machine is_valid_psi_op_tag(tag: u8) -> bool { transition tag {"
  guard (header.isPrefixOf tokens)
  let fallback :: entries := ((tokens.drop header.length).splitOn ",").reverse | failure
  guard (fallback == ["_", "->", "false", "}", "}"])
  let mut result : List UInt8 := []
  for entry in entries do
    let [literal, "->", "true"] := entry | failure
    let value ← literal.toNat?
    guard (toString value == literal && 0 < value && value ≤ 192 && !result.contains value.toUInt8)
    result := value.toUInt8 :: result
  guard ([188,189,190,191,192].all fun t => result.contains t)
  -- The valid-tag switch and all P_OP_ declarations must be bijective.
  let mut declared : List UInt8 := []
  for (id, _) in s.declarations do
    if id.startsWith "P_OP_" then
      let n ← constant s id "u8"
      guard (0 < n && n ≤ 192 && result.contains n.toUInt8 && !declared.contains n.toUInt8)
      declared := n.toUInt8 :: declared
  guard (result.length == declared.length)
  for (key, tag) in [("P_OP_CALL",33), ("P_OP_CALL_UNIT",34), ("P_OP_BOUND_CALL",35),
      ("P_OP_IO_CALL",185)] do
    guard ((← constant s key "u8") == tag)
  return result

-- The scope is exactly the named files, not arbitrary package discovery.
-- Compare direct public PsiModule signatures by token, including results.
private def inventory (s : Scope) (expected : List String) : Option Unit := do
  let actual := s.declarations.filterMap fun (name, tokens) =>
    if tokens.take 2 == ["public", "machine"] &&
       (tokens.takeWhile (· != "{")).contains "PsiModule" then some name else none
  guard (actual.length == expected.length && expected.all actual.contains)

private def shape (s : Scope) : Option Unit := do
  let header ← lex "public data PsiModule {"
  let actual ← row s "PsiModule"
  guard (header.isPrefixOf actual)
  for field in ["machine_count: u64", "blk_count: u64", "op_count: u64",
      "machine_first_blk: [u64;2048]", "machine_blk_count: [u64;2048]",
      "blk_first_op: [u64;2048]", "blk_op_count: [u64;2048]", "op_tag: [u8;4096]",
      "op_imm: [u64;4096]", "blk_term_tag: [u8;2048]", "ok: bool", "build_invocation: bool"] do
    let wanted ← lex field
    -- Split field terminators only outside array dimensions.
    let mut part : Tokens := []
    let mut inType := false
    let mut hits := 0
    for tok in (actual.drop header.length).dropLast do
      if tok == "[" then inType := true
      if tok == "]" then inType := false
      if tok == ";" && !inType then
        if part.reverse.head? == wanted.head? then
          guard (part.reverse == wanted)
          hits := hits + 1
        part := []
      else
        part := tok :: part
    guard (hits == 1 && part.isEmpty)

structure Limits where
  lower : Nat
  upper : Nat
  normal : Nat
  special : Nat
  ops : Nat
  blocks : Nat
  machines : Nat
  deriving DecidableEq

def standard : Limits := ⟨188,191,143,144,4096,2048,2048⟩

private def tables (codec syncWire : Scope) : Option Limits := do
  inventory codec ["reset_psi_module", "progress_entry_matches", "find_machine_slot",
    "find_block_slot", "measure_frame", "is_boundary_stub_m", "type_byte_size_m",
    "lookup_big_place_size", "psi_env_supports_module"]
  inventory syncWire ["vocabulary", "closed", "supported", "admission_request"]
  shape codec
  exactRow codec "P_OP_FSQRT" "public const P_OP_FSQRT: u8 = 192;"
  exactRow codec "is_sync_op" "public machine is_sync_op(tag: u8) -> bool {
    tag >= P_OP_LOCK_ACQUIRE && tag <= P_OP_SIGNAL_WAIT }"
  exactRow codec "P_OP_LOCK_RELEASE" "public const P_OP_LOCK_RELEASE: u8 = 189;"
  exactRow codec "P_OP_SIGNAL_COMPLETE" "public const P_OP_SIGNAL_COMPLETE: u8 = 190;"
  uses syncWire "use {compiler_psi}/psi.omg; use psi_wire_codec.omg as wire;"
  exactRow syncWire "vocabulary" "public machine vocabulary(m: @|wire|::PsiModule) -> u16 {
    transition {
      m.op_count >= |wire|::PSI_MAX_OPS -> 0,
      _ -> scan(m, m.op_count)
    }
    machine scan(m: @|wire|::PsiModule, i: u64) -> u16
      requires i < |wire|::PSI_MAX_OPS terminates by i {
      transition {
        i == 0 -> |wire|::PSI_VOCAB_MARKER,
        |wire|::is_sync_op(m.op_tag[i]) -> VOCABULARY,
        !|wire|::is_valid_psi_op_tag(m.op_tag[i]) -> 0,
        _ -> scan(m, i - 1)
      }
    }
  }"
  return ⟨← constant codec "P_OP_LOCK_ACQUIRE" "u8", ← constant codec "P_OP_SIGNAL_WAIT" "u8",
    ← constant codec "PSI_VOCAB_MARKER" "u16", ← constant syncWire "VOCABULARY" "u16",
    ← constant codec "PSI_MAX_OPS" "u64", ← constant codec "PSI_MAX_BLKS" "u64",
    ← constant codec "PSI_MAX_MACHINES" "u64"⟩

inductive Clause where
  | ok | layout | entry | marker
  deriving DecidableEq, Repr

def clauses : List Clause := [.ok, .layout, .entry, .marker]

private def clause (ts : Tokens) : Option Clause := do
  if ts == (← lex "module.ok") then return .ok
  if ts == (← lex "live_layout(module)") then return .layout
  if ts == (← lex "|wire|::progress_entry_matches(module)") then return .entry
  if ts == (← lex "|sync_wire|::vocabulary(module) == |wire|::PSI_VOCAB_MARKER") then return .marker
  failure

private def progress (s : Scope) : Option (List Clause) := do
  inventory s ["live_layout", "ordinary_execution", "observations_bounded"]
  uses s "use psi_wire_sync.omg as sync_wire; use psi_wire_codec.omg as wire;
    use {compiler_psi}/sync-executable/report.omg as sync_report;"
  exactRow s "reviewed" "machine reviewed(module: @|wire|::PsiModule) -> bool {
    module.op_count < |wire|::PSI_MAX_OPS && module.blk_count < |wire|::PSI_MAX_BLKS &&
    operations(module, module.op_count) && endings(module, module.blk_count)
    machine operations(module: @|wire|::PsiModule, slot: u64) -> bool
      requires slot < |wire|::PSI_MAX_OPS terminates by slot {
      transition {
        slot == 0 -> true,
        module.op_tag[slot] != 126 && !|sync_report|::executable_tag(|sync_report|::saved_tag(module.op_tag[slot], module.op_imm[slot])) -> false,
        _ -> operations(module, slot - 1)
      }
    }
    machine endings(module: @|wire|::PsiModule, slot: u64) -> bool
      requires slot < |wire|::PSI_MAX_BLKS terminates by slot {
      transition {
        slot == 0 -> true,
        !|sync_report|::executable_tag(|sync_report|::saved_terminator(module.blk_term_tag[slot])) -> false,
        _ -> endings(module, slot - 1)
      }
    }
  }"
  exactRow s "live_span" "machine live_span(first: u64, count: u64, live: u64) -> bool {
    count == 0 || (first > 0 && first <= live && count - 1 <= live - first) }"
  exactRow s "live_layout" "public machine live_layout(module: @|wire|::PsiModule) -> bool {
    module.op_count < |wire|::PSI_MAX_OPS && module.blk_count < |wire|::PSI_MAX_BLKS &&
    module.machine_count < |wire|::PSI_MAX_MACHINES && machines(module, module.machine_count) &&
    block_spans(module, module.blk_count)
    machine machines(module: @|wire|::PsiModule, slot: u64) -> bool
      requires slot < |wire|::PSI_MAX_MACHINES terminates by slot {
      transition {
        slot == 0 -> true,
        !live_span(module.machine_first_blk[slot], module.machine_blk_count[slot], module.blk_count) -> false,
        _ -> machines(module, slot - 1)
      }
    }
    machine block_spans(module: @|wire|::PsiModule, slot: u64) -> bool
      requires slot < |wire|::PSI_MAX_BLKS terminates by slot {
      transition {
        slot == 0 -> true,
        !live_span(module.blk_first_op[slot], module.blk_op_count[slot], module.op_count) -> false,
        _ -> block_spans(module, slot - 1)
      }
    }
  }"
  exactRow s "observes" "machine observes(
    module: @|wire|::PsiModule,
    index: u64
) -> bool
    requires index < |wire|::PSI_MAX_OPS
{
    module.op_tag[index] == |wire|::P_OP_ATOMIC_ACCESS && ((module.op_imm[index] >> 8) & 15) != 2
}"
  exactRow s "has_observation" "machine has_observation(
    module: @|wire|::PsiModule,
    count: u64
) -> bool
    requires count < |wire|::PSI_MAX_OPS
    terminates by count
{
    transition {
        count == 0 -> false,
        observes(module, count) -> true,
        _ -> has_observation(module, count - 1)
    }
}"
  exactRow s "observations_bounded" "public machine observations_bounded(
    module: @|wire|::PsiModule,
    state: @|wire|::PsiExecState
) -> bool {
    match {
        module.op_count >= |wire|::PSI_MAX_OPS || !ordinary_execution(module) -> false,
        !has_observation(module, module.op_count) -> true,
        _ -> analyze(module, state)
    }
    machine analyze(
        module: @|wire|::PsiModule,
        state: @|wire|::PsiExecState
    ) -> bool {
        mutable graph: Graph;
        entry(module, @mutable graph, module.entry_machine_id) != 0 && collect(module, @mutable graph, 0) && settle(module, @mutable graph, module.blk_count)
            && frames(@graph, state, state.frame_depth)
    }
    machine frames(
        graph: @Graph,
        state: @|wire|::PsiExecState,
        depth: u64
    ) -> bool
        terminates by depth
    {
        transition {
            depth == 0 -> true,
            depth > |wire|::PSI_MAX_FRAMES -> false,
            _ -> {
                let block: u64 = state.frame_blk[depth - 1];
                let owner: u64 = state.frame_mid[depth - 1];
                transition {
                    block == 0 || block >= |wire|::PSI_MAX_BLKS || owner == 0 -> false,
                    graph.owner[block] as u64 != owner -> false,
                    _ -> frames(graph, state, depth - 1)
                }
            }
        }
    }
}"
  let actual ← row s "ordinary_execution"
  let sig ← lex "public machine ordinary_execution(module: @|wire|::PsiModule) -> bool {"
  guard (sig.isPrefixOf actual && actual.getLast? == some "}")
  let terms := ((actual.drop sig.length).dropLast).splitOn "&&"
  guard (terms.length ≤ 8)
  -- Preserve the v3 projection of the original conjuncts. The mandatory
  -- final conjunct is modeled separately by Compiler.wireGate.
  guard (terms.getLast? == some (← lex "reviewed(module)"))
  terms.dropLast.mapM clause

private def startup (s : Scope) : Option Unit := do
  inventory s ["start_with_program"]
  uses s "use psi_wire_codec.omg as wire; use psi_wire_eval.omg as frames;
          use psi_wire_progress.omg as progress;"
  exactRow s "Start" "public data Start [copy] {
    case Ready; case InvalidEntry; case UnprovedProgress; }"
  exactRow s "Entry" "public data Entry [copy] {
    case Application; case Host;
    case EntryRam(slot: u64, position: u64, value: u64);
    case BuildPlanToken(ticket: u64); }"
  let _ ← outer s "start_with_program"
    "public machine start_with_program(program: @|wire|::PsiModule, entry: Entry,
        budget: u64, state: @mutable |wire|::PsiExecState) -> Start {
      state.frame_depth = 0;
      |wire|::reset_shapes(state, 0);
      |wire|::reset_act_pool(@mutable state.act_pool);
      state.work_budget = budget;
      state.steps = 0;
      state.pending_native_provider_step = 0;
      state.retained_provider_home_count = 0;
      let admitted: bool = match entry {
        Entry::Host -> true,
        Entry::BuildPlanToken { ticket } -> !program.build_invocation && ticket != 0,
        _ -> !program.build_invocation
      };
      transition {
        !program.ok || program.entry_machine_id == 0 || !admitted -> Start::InvalidEntry,
        !|progress|::observations_bounded(program, state) -> Start::UnprovedProgress,
        _ -> {
          let slot: u64 = |wire|::find_machine_slot(program, program.entry_machine_id);
          transition slot > 0 && slot < |wire|::PSI_MAX_MACHINES {
            true -> start_frame(program, entry, slot, state),
            _ -> Start::InvalidEntry
          }
        }
      }"
  return ()

private def execution (s : Scope) : Option Unit := do
  inventory s ["resume", "resume_until"]
  uses s "use {compiler_foundation}/program.omg as arena; use {compiler_psi}/psi.omg;
    use {compiler_psi}/sync-executable/report.omg as sync_report;
    use psi_wire_codec.omg as pw_cod; use psi_wire_eval.omg as pw_evl;
    use psi_wire_exec.omg as pw_exe; use psi_wire_progress.omg as progress;"
  exactRow s "Mode" "public data Mode [copy] {
    case Application; case Host; case BuildRequests; case BuildPlan; }"
  exactRow s "resume" "public machine resume(m: @|pw_cod|::PsiModule,
    st: @mutable |pw_cod|::PsiExecState, mode: Mode) -> |pw_cod|::PsiHostStep {
    resume_until(m, st, mode, 0) }"
  let loop ← outer s "resume_until"
    "public machine resume_until(m: @|pw_cod|::PsiModule, st: @mutable |pw_cod|::PsiExecState,
      mode: Mode, additional: u64) -> |pw_cod|::PsiHostStep {
      let accepted: bool = match mode {
        Mode::BuildRequests -> m.build_invocation && m.ok,
        _ -> !m.build_invocation
      };
      let budget: u64 = match {
        mode in Mode::Host && additional < 18446744073709551615u64 -> additional + 1,
        mode in Mode::Host -> additional,
        _ -> st.work_budget
      };
      transition accepted && |progress|::observations_bounded(m, st) {
        true -> resume_operations(m, st, mode, budget),
        _ -> stopped(|pw_cod|::PSI_OUTCOME_FAULTED, 0)
      }"
  exactRow loop "stopped" "machine stopped(status: u8, frame: u64) -> |pw_cod|::PsiHostStep {
    |pw_cod|::PsiHostStep { status: status, exit_code: 0, frame: frame, oidx: 0, cid: 0 } }"
  exactRow loop "resume_operations"
    "machine resume_operations(m: @|pw_cod|::PsiModule, st: @mutable |pw_cod|::PsiExecState,
      mode: Mode, remaining: u64) -> |pw_cod|::PsiHostStep terminates by remaining {
      let used: u64 = st.steps;
      transition {
        st.frame_depth == 0 || st.frame_depth > |pw_cod|::PSI_MAX_FRAMES ->
          stopped(|pw_cod|::PSI_OUTCOME_FAULTED, 0),
        remaining == 0 || used >= st.work_budget || used >= 18446744073709551615u64 ->
          stopped(|pw_cod|::PSI_OUTCOME_PAUSED, 0),
        _ -> {
          let result_step: |pw_cod|::PsiHostStep = run_step(m, st, mode, used);
          transition result_step.status == 0 && (mode in Mode::Application ||
              mode in Mode::BuildPlan || (mode in Mode::Host && remaining > 1)) {
            true -> resume_operations(m, st, mode, remaining - 1),
            _ -> result_step
          }
        }
      }
    }"
  exactRow loop "run_step"
    "machine run_step(m: @|pw_cod|::PsiModule, st: @mutable |pw_cod|::PsiExecState,
      mode: Mode, cur_steps: u64) -> |pw_cod|::PsiHostStep
      requires st.frame_depth >= 1, st.frame_depth <= |pw_cod|::PSI_MAX_FRAMES,
      cur_steps < 18446744073709551615u64 {
      st.steps = cur_steps + 1;
      let f: u64 = st.frame_depth - 1;
      let bslot: u64 = st.frame_blk[f];
      let pc: u64 = st.frame_pc[f];
      let step: |pw_cod|::PsiHostStep = match bslot > 0 && bslot <= m.blk_count &&
          bslot < |pw_cod|::PSI_MAX_BLKS && pc <= m.blk_op_count[bslot] {
        true -> dispatch_block(m, st, mode, f, bslot, pc),
        _ -> |pw_cod|::PsiHostStep {
          status: |pw_cod|::PSI_OUTCOME_FAULTED, exit_code: 0, frame: f, oidx: 0, cid: 0 }
      };
      match {
        step.status == |pw_cod|::PSI_STEP_NATIVE_PROVIDER && st.pending_native_provider_step != 0 -> {
          st.steps = cur_steps;
        },
        step.status == |pw_cod|::PSI_STEP_NATIVE_PROVIDER -> {
          st.pending_native_provider_step = st.steps;
        },
        step.status == |pw_cod|::PSI_STEP_BUILD_REQUEST -> {
          st.steps = cur_steps;
        },
        _ -> {}
      };
      step
    }"
  exactRow loop "dispatch_block"
    "machine dispatch_block(m: @|pw_cod|::PsiModule, st: @mutable |pw_cod|::PsiExecState,
      mode: Mode, f: u64, bslot: u64, pc: u64) -> |pw_cod|::PsiHostStep
      requires st.frame_depth >= 1, st.frame_depth <= |pw_cod|::PSI_MAX_FRAMES,
      f < |pw_cod|::PSI_MAX_FRAMES, bslot < |pw_cod|::PSI_MAX_BLKS {
      let ocnt: u64 = m.blk_op_count[bslot];
      let fop: u64 = m.blk_first_op[bslot];
      transition pc < ocnt && fop < |pw_cod|::PSI_MAX_OPS && pc < |pw_cod|::PSI_MAX_OPS - fop {
        true -> maybe_host(m, st, mode, f, fop + pc),
        _ -> {
          transition pc >= ocnt {
            true -> completed(f, run_term(m, st, f, bslot)),
            _ -> stopped(|pw_cod|::PSI_OUTCOME_FAULTED, f)
          }
        }
      }
    }"

  exactRow loop "maybe_host" "machine maybe_host(
        m: @|pw_cod|::PsiModule,
        st: @mutable |pw_cod|::PsiExecState,
        mode: Mode,
        f: u64,
        oidx: u64
    ) -> |pw_cod|::PsiHostStep
        requires st.frame_depth >= 1, st.frame_depth <= |pw_cod|::PSI_MAX_FRAMES, f < |pw_cod|::PSI_MAX_FRAMES, oidx < |pw_cod|::PSI_MAX_OPS
    {
        let tag: u8 = m.op_tag[oidx];
        let cid: u64 = m.op_arg0[oidx];
        let is_call: bool = tag == |pw_cod|::P_OP_CALL || tag == |pw_cod|::P_OP_CALL_UNIT || tag == |pw_cod|::P_OP_BOUND_CALL;
        let is_service: bool = (cid >= |pw_cod|::HOST_SVC_MIN && cid <= |pw_cod|::HOST_SVC_MAX) || cid == |pw_cod|::HOST_SVC_FOREIGN_LLDIV || cid == |pw_cod|::HOST_SVC_FOREIGN_MEMSET;
        transition {
            (is_call || tag == |pw_cod|::P_OP_IO_CALL) && |sync_report|::saved_tag(tag, m.op_imm[oidx]) != 38 -> stopped(|pw_cod|::PSI_OUTCOME_FAULTED, f),
            mode in Mode::Application -> completed(f, dispatch_op(m, st, f, oidx)),
            mode in Mode::BuildPlan && is_call && cid >= |pw_cod|::HOST_BUILD_PRODUCT && cid <= |pw_cod|::HOST_BUILD_OPT_ENABLE -> yield_host(st, f, oidx, cid),
            mode in Mode::BuildPlan -> completed(f, dispatch_op(m, st, f, oidx)),
            m.build_invocation && is_call && m.op_build_request[oidx] != 0 ->
                |pw_cod|::PsiHostStep {
                    status: |pw_cod|::PSI_STEP_BUILD_REQUEST,
                    exit_code: 0,
                    frame: f,
                    oidx: oidx,
                    cid: m.op_source_boundary[oidx] as u64
                },
            m.build_invocation && (tag == |pw_cod|::P_OP_IO_CALL || (is_call && m.op_source_boundary[oidx] != 0 && m.op_source_boundary[oidx] as u64 == cid)) ->
                |pw_cod|::PsiHostStep {
                    status: |pw_cod|::PSI_OUTCOME_FAULTED,
                    frame: f,
                    oidx: oidx,
                    cid: cid,
                    exit_code: 0
                },
            !m.build_invocation && tag == |pw_cod|::P_OP_IO_CALL -> yield_host(st, f, oidx, |pw_cod|::HOST_SVC_IO_CALL),
            !m.build_invocation && is_call && m.has_native_provider_calls && m.op_native_provider_import[oidx] != 0 ->
                |pw_cod|::PsiHostStep {
                    status: |pw_cod|::PSI_STEP_NATIVE_PROVIDER,
                    exit_code: 0,
                    frame: f,
                    oidx: oidx,
                    cid: m.op_native_provider_import[oidx] as u64
                },
            !m.build_invocation && is_call && is_service -> yield_host(st, f, oidx, cid),
            _ -> completed(f, dispatch_op(m, st, f, oidx))
        }
    }"

structure Program where
  limits : Limits
  tags : List UInt8
  checks : List Clause

private def readScope (s : String) : Option Scope := do parseScope (← lex s)

def project (src : Sources) : Option Program := do
  let codec ← readScope src.codec
  let limits ← tables codec (← readScope src.syncWire)
  guard ((← constant codec "PSI_MAX_FRAMES" "u64") == 1024)
  guard ((← constant codec "P_OP_ATOMIC_ACCESS" "u8") == 93)
  let tags ← opTable codec
  let checks ← progress (← readScope src.progress)
  startup (← readScope src.startup)
  execution (← readScope src.execution)
  return ⟨limits, tags, checks⟩

-- The grammar retains the actual opcode table and conjunction operands.
-- The verifier cannot insert missing clauses or tolerate different bounds.
def Supported (p : Program) : Prop :=
  p.limits = standard ∧ ∀ k ∈ clauses, k ∈ p.checks

instance (p : Program) : Decidable (Supported p) := by
  unfold Supported
  infer_instance

def check (src : Sources) : Option Program := do
  let p ← project src
  if Supported p then some p else none

variable {src : Sources} {p : Program}

theorem check_exact :
    check src = some p ↔ project src = some p ∧ Supported p := by
  cases e : project src with
  | none => simp [check, e]
  | some q =>
    by_cases valid : Supported q
    · simp [check, e, valid]; grind
    · simp [check, e, valid]; grind

-- Supply the actual decoded validity table, never a caller-defined predicate.
def bindTable (p : Program) (m : Module) : Module :=
  { m with valid := p.tags.contains }

def mark (p : Program) (m : Module) : Nat → UInt16
  | 0 => p.limits.normal.toUInt16
  | n+1 =>
    let t := m.tag (n+1)
    if decide (t ≥ p.limits.lower.toUInt8) && decide (t ≤ p.limits.upper.toUInt8)
      then p.limits.special.toUInt16
    else if !p.tags.contains t then 0 else mark p m n

def checkedSpans (t : Table) (live : UInt64) : Nat → Bool
  | 0 => true
  | n+1 =>
    let first := t.first (n+1)
    let count := t.count (n+1)
    if !(count == 0 || (decide (first > 0) && decide (first ≤ live) &&
        decide (count - 1 ≤ live - first))) then false
    else checkedSpans t live n

def atom (p : Program) (m : Module) : Clause → Bool
  | .ok => m.ok
  | .entry => m.entryMatches
  | .layout =>
    decide (m.ops < p.limits.ops.toUInt64) &&
    decide (m.blocks < p.limits.blocks.toUInt64) &&
    decide (m.machines < p.limits.machines.toUInt64) &&
    checkedSpans m.machine m.blocks m.machines.toNat &&
    checkedSpans m.block m.ops m.blocks.toNat
  | .marker =>
    let v := if m.ops ≥ p.limits.ops.toUInt64 then 0 else mark p m m.ops.toNat
    v == p.limits.normal.toUInt16

def evaluate (p : Program) (m : Module) := p.checks.all (atom p m)

private theorem spans_match (t : Table) (live : UInt64) (n : Nat) :
    checkedSpans t live n = spans t live n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [checkedSpans, spans, ih]; rfl

theorem mark_matches (accepted : check src = some p) (m : Module) (n : Nat) :
    mark p m n = scan (bindTable p m) n := by
  have limits := (check_exact.mp accepted).2.1
  induction n with
  | zero => rw [mark, limits]; rfl
  | succ n ih => simp only [mark, scan, limits, ih]; rfl

theorem ordinary_matches (accepted : check src = some p) (m : Module) :
    evaluate p m = ordinary (bindTable p m) := by
  obtain ⟨limits, full⟩ := (check_exact.mp accepted).2
  have eq : evaluate p m = clauses.all (atom p m) := by
    apply Bool.eq_iff_iff.mpr
    simp only [evaluate, List.all_eq_true]
    constructor
    · exact fun h k member => h k (full k member)
    · intro h k _
      apply h
      cases k <;> simp [clauses]
  rw [eq]
  simp only [clauses, List.all_cons, List.all_nil, atom, spans_match, mark_matches accepted,
    limits, Bool.and_true, Bool.and_assoc, ordinary, liveLayout, vocabulary, bindTable]
  rfl

-- Treat the rest of the progress analysis and the remaining prerequisites
-- for frame construction as arbitrary Booleans.
def start (p : Program) (m : Module) (permitted observes analysis frame : Bool) :=
  let bounded := if decide (m.ops ≥ p.limits.ops.toUInt64) || !evaluate p m then false
                 else if !observes then true else analysis
  if !m.ok || !permitted then false else if !bounded then false else frame

theorem start_guarded (accepted : check src = some p)
    {m : Module} {permitted observes analysis frame : Bool}
    (ran : start p m permitted observes analysis frame = true) :
    ordinary (bindTable p m) = true := by
  by_cases ok : evaluate p m = true
  · exact ordinary_matches accepted m ▸ ok
  simp [start, ok] at ran

def resume (p : Program) (m : Module) (build : Bool) (mode : Mode) (observes analysis : Bool) :=
  let allowed := match mode with
    | .buildRequests => build && m.ok
    | _ => !build
  allowed && (if decide (m.ops ≥ p.limits.ops.toUInt64) || !evaluate p m then false
              else if !observes then true else analysis)

-- Graph construction and the fixed-point solver are separate obligations.
-- The continuation check consumes their fresh ownership table. Slot zero
-- is reserved. The active stack is indexed from zero, including callers.
structure Frames where
  block : Nat → Nat
  machine : Nat → Nat
  assigned : Nat → Nat

def covered (f : Frames) (i : Nat) : Prop :=
  0 < f.block i ∧ f.block i < 2048 ∧ f.machine i ≠ 0 ∧ f.assigned (f.block i) = f.machine i

def frames (f : Frames) : Nat → Bool
  | 0 => true
  | i+1 => if i+1 > 1024 then false
    else if f.block i = 0 ∨ f.block i ≥ 2048 ∨ f.machine i = 0 then false
    else if f.assigned (f.block i) ≠ f.machine i then false
    else frames f i

theorem frames_live (f : Frames) (n : Nat) :
    frames f n = true ↔ n ≤ 1024 ∧ ∀ i < n, covered f i := by
  induction n with
  | zero => simp [frames]
  | succ n ih =>
    rw [frames]
    split
    · simp; omega
    next fits =>
      have step : (∀ i < n+1, covered f i) ↔ (∀ i < n, covered f i) ∧ covered f n := by
        constructor
        · exact fun h => ⟨fun i lt => h i (by omega), h n (by omega)⟩
        · rintro ⟨prior, last⟩ i lt
          by_cases h : i = n
          · exact h.symm ▸ last
          exact prior i (by omega)
      rw [step]
      unfold covered
      unfold covered at ih
      split
      · simp; omega
      split
      · simp; omega
      rw [ih]
      constructor
      · exact fun h => ⟨by omega, h.2, by omega, by omega, by omega, by omega⟩
      · exact fun h => ⟨by omega, h.2.1⟩

def observation (m : Module) (imm : Nat → UInt64) (i : Nat) : Bool :=
  m.tag i == 93 && ((imm i >>> 8) &&& 15) != 2

def scans (m : Module) (imm : Nat → UInt64) : Nat → Bool
  | 0 => false
  | n+1 => if observation m imm (n+1) then true else scans m imm n

theorem resume_bounded {m : Module} {build analysis : Bool} {mode : Mode} {imm : Nat → UInt64}
    {i depth : Nat} {f : Frames}
    (entered : resume p m build mode (scans m imm m.ops.toNat) (analysis && frames f depth) = true)
    (live : 0 < i ∧ i ≤ m.ops.toNat) (observed : observation m imm i = true) :
    analysis = true ∧ depth ≤ 1024 ∧ ∀ j < depth, covered f j := by
  have scan : ∀ n, i ≤ n → scans m imm n = true := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro lt
      rw [scans]
      split
      · rfl
      next absent =>
        by_cases last : i = n+1
        · subst i; contradiction
        exact ih (by omega)
  have checked := (Bool.and_eq_true _ _ |>.mp entered).2
  simp [scan _ live.2, frames_live] at checked
  exact checked.2

def dispatch (p : Program) (m : Module) (slot pc : Nat) : Option Nat :=
  if 0 < slot ∧ slot ≤ m.blocks.toNat ∧ slot < p.limits.blocks ∧ pc ≤ (m.block.count slot).toNat then
    let first := (m.block.first slot).toNat
    if pc < (m.block.count slot).toNat ∧ first < p.limits.ops ∧ pc < p.limits.ops - first
    then some (first + pc) else none
  else none

-- The initial frame and every later frame may be adversarial. This matches
-- the immutable-module guard once, without assuming continuity of the PC.
theorem dispatch_plain (accepted : check src = some p)
    {m : Module} {build : Bool} {mode : Mode} {slot pc index : Nat}
    {observes analysis : Bool} (entered : resume p m build mode observes analysis = true)
    (fetched : dispatch p m slot pc = some index) :
    0 < index ∧ index ≤ m.ops.toNat ∧ index < 4096 ∧
    m.tag index ∈ p.tags ∧ sync (m.tag index) = false := by
  have passed : evaluate p m = true := by
    by_cases h : evaluate p m = true
    · exact h
    simp [resume, h] at entered
  have gate := (Bool.and_eq_true _ _).mp entered
  have original := (Bool.and_eq_true _ _).mpr ⟨gate.1, passed⟩
  rw [ordinary_matches accepted] at original
  unfold dispatch at fetched
  rw [(check_exact.mp accepted).2.1] at fetched
  have h := loop_plain (m := bindTable p m) (build := build) (mode := mode)
    (slot := slot) (pc := pc) (index := index) original fetched
  obtain ⟨fits, lo, hi, valid, clear⟩ := h
  exact ⟨lo, hi, fits, by simpa [bindTable] using valid, clear⟩

theorem raw_denied (accepted : check src = some p) {m : Module} {i : Nat}
    (lo : 0 < i) (hi : i ≤ m.ops.toNat) (op : sync (m.tag i) = true) :
    (∀ a b c d, start p m a b c d = false) ∧
    (∀ build mode observes analysis, resume p m build mode observes analysis = false) := by
  have denied := sync_refused (m := bindTable p m) lo hi op
  simp [start, resume, ordinary_matches accepted, denied]

#print axioms check_exact
#print axioms mark_matches
#print axioms ordinary_matches
#print axioms start_guarded
#print axioms frames_live
#print axioms resume_bounded
#print axioms dispatch_plain
#print axioms raw_denied
end Omega.Synchronization.Psi.GuardSource
