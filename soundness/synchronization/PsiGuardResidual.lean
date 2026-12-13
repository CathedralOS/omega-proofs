import PsiGuardInventory

namespace Omega.Synchronization.Psi.GuardResidual

open GuardInventory
open RawGuard (Gate Module)

-- Exact token comparisons never mine a source body for an isolated call.
-- A branch hole must be one balanced block in an already guarded arm.
inductive Pattern where
  | exactText (text : String)
  | begins (text : String)
  | ends (text : String)
  | block (before after : String)

private def oneBlock (ts : Tokens) : Bool := Id.run do
  if ts.head? != some "{" || ts.getLast? != some "}" then return false
  let mut depth := 0
  for t in ts.dropLast do
    if t == "{" then depth := depth + 1
    if t == "}" then depth := depth - 1
    if depth == 0 then return false
  return depth == 1

def matchesBody (ts : Tokens) : Pattern → Option Unit
  | .exactText text => do guard (ts == (← tokenize text))
  | .begins text => do guard ((← tokenize text).isPrefixOf ts)
  | .ends text => do guard ((← tokenize text).isSuffixOf ts)
  | .block before after => do
    let start ← tokenize before
    let stop ← tokenize after
    guard (start.isPrefixOf ts && stop.isSuffixOf ts)
    guard (oneBlock ((ts.drop start.length).take (ts.length - start.length - stop.length)))

private def scope (src : String) : Option GuardSource.Scope := do
  GuardSource.parseScope (← tokenize src)

private def find (s : GuardSource.Scope) (name : String) (exposed : Bool)
    (pattern : Pattern) : Option GuardSource.Scope := do
  let ts ← s.declarations.lookup name
  let hdr := if exposed then ["public", "machine", name, "("] else ["machine", name, "("]
  guard (hdr.isPrefixOf ts && ts.getLast? == some "}")
  let "{" :: rest := ts.dropLast.dropWhile (· != "{") | failure
  let (main, nested) := rest.span (· != "machine")
  matchesBody main pattern
  let children ← GuardSource.parseScope nested
  guard (children.imports.isEmpty && children.declarations.all fun d => d.2.head? == some "machine")
  return children

private def localBody (s : GuardSource.Scope) (name text : String) : Option Unit := do
  discard <| find s name false (.exactText text)

private def symbolic (s : GuardSource.Scope) (name type value : String) : Option Unit := do
  let row ← s.declarations.lookup name
  guard (row == ["public", "const", name, ":", type, "=", value, ";"])

-- A route describes successful passage of the guard, not the behavior
-- of arbitrary helpers after it. Delegation uses the gate of the callee.
structure Route where
  file : String
  name : String
  gate : Gate
  pattern : Pattern

private def fault :=
  "|pw_cod|::PsiExecResult { outcome: |pw_cod|::PSI_OUTCOME_FAULTED, exit_code: 0, steps_used: 0 }"

private def wireRoutes : List Route := [
  ⟨wire, "run_psi_module", .launch, .exactText (
    "transition |startup|::start_with_program(m, |startup|::Entry::Application, budget, st) {
      |startup|::Start::Ready -> {
        let completed: |pw_cod|::PsiHostStep = |execution|::resume(m, st, |execution|::Mode::Application);
        |pw_cod|::PsiExecResult { outcome: completed.status, exit_code: completed.exit_code, steps_used: st.steps }
      }, _ -> " ++ fault ++ " }")⟩,
  ⟨wire, "run_psi_module_with_env", .launch, .exactText (
    "transition m.ok && |pw_cod|::psi_env_supports_module(m, env) {
      true -> run_psi_module(m, budget, st), _ -> " ++ fault ++ " }")⟩,
  ⟨wire, "psi_act_step", .launch, .exactText (
    "transition act_id > 0 && act_id <= pool.count && act_id < 8 {
      true -> chk_step(pool, act_id, step_tag, m, budget, st), _ -> " ++ fault ++ " }")⟩,
  ⟨wire, "run_psi_build_module", .launch, .exactText
    "|pw_cod|::reset_build_plan_host(host, ticket);
     let entry: |startup|::Entry = |startup|::Entry::BuildPlanToken { ticket: ticket };
     transition |startup|::start_with_program(m, entry, budget, st) {
       |startup|::Start::Ready -> serve(m, budget, st, host),
       |startup|::Start::UnprovedProgress -> fail_start(host, |chk|::CHK_PRIVATE_PROGRESS_UNPROVED),
       |startup|::Start::InvalidEntry -> fail_start(host, |chk|::CHK_BUILD_EVAL_TICKET) }"⟩,
  ⟨wire, "psi_exec_step_or_host", .untilHost,
    .exactText "|execution|::resume(m, st, |execution|::Mode::Host)"⟩,
  ⟨wire, "psi_exec_until_host", .untilHost,
    .exactText "|execution|::resume_until(m, st, |execution|::Mode::Host, additional)"⟩,
  ⟨wire, "psi_exec_step_for_build", .buildStep,
    .exactText "|execution|::resume(m, st, |execution|::Mode::BuildRequests)"⟩,
  ⟨wire, "psi_exec_init_host", .launch, .exactText
    "let entry: |startup|::Entry = match has_ram {
       true -> |startup|::Entry::EntryRam { slot: ram_slot, position: ram_pos, value: ram_val },
       _ -> |startup|::Entry::Host };
     transition |startup|::start_with_program(m, entry, budget, st) {
       |startup|::Start::Ready -> true, _ -> false }"⟩,
  ⟨wire, "psi_host_read_arg", .indexed,
    .exactText "|pw_evl|::psi_host_read_arg(m, st, f, oidx, arg_idx)"⟩,
  ⟨wire, "psi_host_write_ret", .indexed,
    .exactText "|pw_evl|::psi_host_write_ret(m, st, f, oidx, rval)"⟩]

private def indexed := "transition f < |pw_cod|::PSI_MAX_FRAMES && oidx < |pw_cod|::PSI_MAX_OPS &&
  oidx > 0 && oidx <= m.op_count && |progress|::ordinary_execution(m)"

private def directRoutes : List Route := [
  ⟨evalFile, "psi_host_read_arg", .indexed,
    .exactText (indexed ++ " { true -> do_rd(m, st, f, oidx, arg_idx), _ -> 0 }")⟩,
  ⟨evalFile, "psi_host_write_ret", .indexed,
    .exactText (indexed ++ " { true -> do_wr(m, st, f, oidx, rval), _ -> {} }")⟩,
  ⟨evalFile, "exec_build_host_call", .indexed, .exactText
    "let cid: u64 = m.op_arg0[oidx]; let first_ca: u64 = m.op_arg1[oidx];
     let cnt: u64 = m.op_imm[oidx]; let dst: u64 = m.op_dst[oidx];
     let got_ticket: u64 = read_host_arg(m, st, f, first_ca, cnt, 0);
     let a1: u64 = read_host_arg(m, st, f, first_ca, cnt, 1);
     let a2: u64 = read_host_arg(m, st, f, first_ca, cnt, 2);
     let tag: u8 = m.op_tag[oidx];
     let call: bool = tag == |pw_cod|::P_OP_CALL || tag == |pw_cod|::P_OP_CALL_UNIT || tag == |pw_cod|::P_OP_BOUND_CALL;
     transition oidx > 0 && oidx <= m.op_count && |progress|::ordinary_execution(m) &&
       call && cnt >= 1 && host.activation_ticket != 0 && got_ticket == host.activation_ticket {
       true -> dispatch_host(st, f, dst, cid, a1, a2, host),
       _ -> fail_host(host, |chk|::CHK_BUILD_EVAL_TICKET) }"⟩,
  ⟨exec, "eval_simple_op", .leaf, .exactText
    "transition { oidx == 0 || oidx > m.op_count || !|progress|::ordinary_execution(m) -> false,
        |sync_report|::saved_tag(m.op_tag[oidx], m.op_imm[oidx]) != 0 -> false,
       _ -> eval_simple_inner(m, st, f, oidx) }"⟩]


private def pending := "pending_provider_request(module, state, request, request_step)"
private def request := pending ++ " && request.frame < |pw_cod|::PSI_MAX_FRAMES &&
  request.oidx < |pw_cod|::PSI_MAX_OPS"

private def hostFault := "PsiHostRunResult { outcome: |psi_wire|::PSI_OUTCOME_FAULTED, exit_code: 0,"
private def resumeFault (reason : String) := hostFault ++
  " steps_used: state.steps, host_calls: previous.host_calls, host_err: " ++ reason ++
  ", entry_ram_slot: previous.entry_ram_slot, exited_via_host: false } }"

private def hostRoutes : List Route := [
  ⟨host, "complete_native_provider_result", .provider, .block
    ("transition " ++ request ++ " { true ->") ", _ -> CHK_HOST_DENIED }"⟩,
  ⟨host, "pending_native_provider_signature", .provider, .block
    ("mutable absent: PendingNativeProviderSignature;
      transition request.cid > 0 && request.cid <= 32 && request.oidx < |pw_cod|::PSI_MAX_OPS &&
      " ++ pending ++ " { true ->") ", _ -> absent }"⟩,
  ⟨host, "read_native_provider_argument", .provider, .block
    ("let refused: ProviderArgument = ProviderArgument { status: CHK_HOST_DENIED, guest_address: 0 };
      transition " ++ request ++ " && byte_count > 0 && byte_count <= |pw_cod|::PSI_MAX_MEM {
      true ->") ", _ -> refused }"⟩,
  ⟨host, "retain_native_provider_argument", .provider, .block
    "mutable unused_staging: [u8; 1];
     let argument: ProviderArgument = read_native_provider_argument(
       module, state, request, request_step, argument_index, PROVIDER_ARGUMENT_BORROW,
       byte_count, @mutable unused_staging[..] );
     let home_count: u64 = state.retained_provider_home_count;
     transition { argument.status != CHK_HOST_OK -> argument,
       provider_instance == 0 || occurrence == 0 ||
       find_retained_provider_home(state, provider_instance, occurrence, argument.guest_address, 0) <
         |pw_cod|::PSI_MAX_RETAINED_PROVIDER_HOMES ->
         ProviderArgument { status: CHK_HOST_DENIED, guest_address: 0 },
       home_count >= |pw_cod|::PSI_MAX_RETAINED_PROVIDER_HOMES ->
         ProviderArgument { status: CHK_HOST_LIMIT, guest_address: 0 },
       _ ->" "}"⟩,
  ⟨host, "psi_run_module_with_host", .resume, .exactText (
    "mutable ram_slot: u64 = 0;
     let ram_rc: u8 = match { !|progress|::ordinary_execution(m) -> CHK_HOST_DENIED,
       cfg.has_entry_ram -> |pmem|::psi_mem_seed_entry_ram(mem, cfg.entry_ram_size,
         cfg.entry_ram_pos, cfg.entry_ram_val, @mutable ram_slot), _ -> CHK_HOST_OK };
     transition ram_rc != CHK_HOST_OK { true -> " ++ hostFault ++
       "steps_used: 0, host_calls: 0, host_err: ram_rc, entry_ram_slot: 0, exited_via_host: false },
       _ -> boot_and_run(m, cfg, ram_slot, st, mem, env) }")⟩,
  ⟨host, "psi_resume_native_provider_with_host", .provider, .exactText (
    "let matching_suspension: bool = previous.host_err == CHK_HOST_NATIVE_PROVIDER_UNAVAILABLE &&
       previous.steps_used == state.steps;
     let status: u8 = match matching_suspension {
       true -> complete_native_provider_result(module, state, request, previous.steps_used, result_bytes),
       _ -> CHK_HOST_DENIED };
     let answered_calls: u64 = match previous.host_calls < 1000000000 {
       true -> previous.host_calls + 1, _ -> previous.host_calls };
     let remaining_steps: u64 = match state.steps <= state.work_budget {
       true -> state.work_budget - state.steps, _ -> 0 };
     transition status == CHK_HOST_OK {
       true -> run_host_steps(module, previous.entry_ram_slot, answered_calls, remaining_steps,
         state, memory, environment), _ -> " ++ resumeFault "status")⟩,
  ⟨host, "psi_resume_after_byte", .resume, .block
    "transition previous.outcome == |psi_wire|::PSI_OUTCOME_PAUSED && previous.host_err == CHK_HOST_OK &&
        input_pending(environment) && host_has_cap( environment, HOST_CAP_STDIN ) &&
        previous.steps_used == state.steps && state.steps <= state.work_budget && tag <= 2 &&
        (tag == 1 || value == 0) && |progress|::ordinary_execution(module) { true ->"
    (", _ -> " ++ resumeFault "CHK_HOST_DENIED")⟩,
  ⟨host, "psi_resume_after_line", .resume, .block
    "let slot: u64 = environment.pending_line_result; let capacity: u64 = environment.line_capacity;
        let valid: bool = match tag { 1 -> count > 0 && count <= capacity, 2 -> count < capacity,
        3 -> count == capacity, 4 -> count < capacity, _ -> false };
        transition previous.outcome == |psi_wire|::PSI_OUTCOME_PAUSED && previous.host_err == CHK_HOST_OK &&
        line_pending(environment) && valid && host_has_cap( environment, HOST_CAP_STDIN ) &&
        previous.steps_used == state.steps && state.steps <= state.work_budget &&
        slot <= |pw_cod|::PSI_MAX_MEM - 16 && |progress|::ordinary_execution(module) { true ->"
    (", _ -> " ++ resumeFault "CHK_HOST_DENIED")⟩,
  ⟨host, "psi_resume_after_output", .resume, .block
    "transition previous.outcome == |psi_wire|::PSI_OUTCOME_PAUSED && previous.host_err == CHK_HOST_OK &&
       output_pending(environment) && previous.steps_used == state.steps &&
       state.steps <= state.work_budget && |progress|::ordinary_execution(module) { true ->"
    (", _ -> " ++ resumeFault "CHK_HOST_DENIED")⟩,
  ⟨host, "psi_host_run_batch_inputs", .resume, .exactText
    "out_tsv.results_len = 0; out_tsv.term_len = 0; out_tsv.cases_run = 0; out_tsv.cases_ok = 0;
     htsv_append(@mutable out_tsv.results_buf, @mutable out_tsv.results_len, \"\");
     htsv_append(@mutable out_tsv.term_buf, @mutable out_tsv.term_len, \"\");
     transition inputs_raw.length == 0 {
       true -> {
         run_one_case(m, \"\", 0, cfg, cap_mask, st, mem, env, out_tsv);
         match out_tsv.cases_ok == out_tsv.cases_run && out_tsv.cases_run > 0 {
           true -> 0, _ -> 1 } },
       _ -> walk_lines(m, inputs_raw, 0, 0, cfg, cap_mask, st, mem, env, out_tsv) }"⟩]

def routes := wireRoutes ++ directRoutes ++ hostRoutes

def checkRoute (s : GuardSource.Scope) (r : Route) : Option Unit := do
  let child ← find s r.name true r.pattern
  if r.name == "psi_act_step" then
    discard <| find child "chk_step" false (.ends (
      "transition st_ok && tag_ok { true -> run_step(pool, act_id, m, budget, st), _ -> " ++ fault ++ " }"))
    discard <| find child "run_step" false (.begins
      "let res: |pw_cod|::PsiExecResult = run_psi_module(m, budget, st);")
  if r.name == "run_psi_build_module" then
    discard <| find child "serve" false (.begins
      "let event: |pw_cod|::PsiHostStep = |execution|::resume(m, st, |execution|::Mode::BuildPlan);")
    localBody child "fail_start" ("host.err_code = reason; host.ok = false; " ++ fault)
  if r.name == "psi_host_run_batch_inputs" then
    discard <| find child "run_one_case" false (.begins
      "reset_psi_host_env(env, cap_mask); |pmem|::reset_psi_mem_arena(mem);
       let _seed_rc: u8 = host_console_seed_stdin(env, stdin_line);
       let res: PsiHostRunResult = psi_run_module_with_host(m, cfg, st, mem, env);")

def pendingGuard (s : GuardSource.Scope) : Option Unit := do
  symbolic s "CHK_HOST_OK" "u8" "0"
  symbolic s "CHK_HOST_DENIED" "u8" "216"
  discard <| find s "pending_provider_request" false (.exactText
    "let frame_index: u64 = request.frame; let operation_index: u64 = request.oidx;
     transition request.status == |pw_cod|::PSI_STEP_NATIVE_PROVIDER && !module.build_invocation &&
       module.has_native_provider_calls && request_step != 0 && request_step == state.steps &&
       request_step == state.pending_native_provider_step && frame_index < |pw_cod|::PSI_MAX_FRAMES &&
       state.frame_depth == frame_index + 1 && operation_index > 0 && operation_index <= module.op_count &&
       operation_index < |pw_cod|::PSI_MAX_OPS && |progress|::ordinary_execution(module) {
       true -> {
         let block_index: u64 = state.frame_blk[frame_index];
         let program_counter: u64 = state.frame_pc[frame_index];
         let operation_tag: u8 = module.op_tag[operation_index];
         let is_call: bool = operation_tag == |pw_cod|::P_OP_CALL || operation_tag == |pw_cod|::P_OP_CALL_UNIT ||
           operation_tag == |pw_cod|::P_OP_BOUND_CALL;
         is_call && request.cid > 0 &&
           request.cid == (module.op_native_provider_import[operation_index] as u64) &&
           block_index > 0 && block_index <= module.blk_count && block_index < |pw_cod|::PSI_MAX_BLKS &&
           program_counter < |pw_cod|::PSI_MAX_OPS && program_counter < module.blk_op_count[block_index] &&
           module.blk_first_op[block_index] <= operation_index &&
           program_counter == operation_index - module.blk_first_op[block_index]
       }, _ -> false }")

def innerGuard (s : GuardSource.Scope) : Option Unit := do
  discard <| find s "eval_simple_inner" false (.block
    "let tag: u8 = m.op_tag[oidx]; let rty: u16 = m.op_res_ty[oidx]; let dst: u64 = m.op_dst[oidx];
     let a0: u64 = m.op_arg0[oidx]; let a1: u64 = m.op_arg1[oidx]; let imm: u64 = m.op_imm[oidx];
     let v0: u64 = |pw_cod|::get_val(st, f, a0); let v1: u64 = |pw_cod|::get_val(st, f, a1);
     let v2: u64 = |pw_cod|::get_val(st, f, imm); let pv: u64 = |pw_evl|::get_place(st, f, a0);
     transition {
       m.native_code_layout_count > 0 && m.code_layout_field[oidx] == 1 &&
         tag == |pw_cod|::P_OP_FIELD_READ -> read_layout_field(m, st, f, dst, pv, imm),
       m.native_code_layout_count > 0 && m.code_layout_field[oidx] == 2 &&
         tag == |pw_cod|::P_OP_DEREF_FIELD_READ ->"
    ", |pw_cod|::is_sync_op(tag) -> false,
       tag <= 95 -> eval_lo(m, st, f, tag, rty, dst, a0, a1, imm, v0, v1, v2, pv),
       _ -> eval_hi(m, st, f, tag, rty, dst, a0, a1, imm, v0, v1, v2, pv) }")

def codecGuard (s : GuardSource.Scope) : Option Unit := do
  symbolic s "PSI_FORMAT_MARKER" "u16" "321"
  symbolic s "PSI_VOCAB_MARKER" "u16" "143"
  symbolic s "PSI_MAX_BYTES" "u64" "131072"
  symbolic s "P_OP_FIELD_READ" "u8" "47"
  symbolic s "P_OP_DEREF_FIELD_READ" "u8" "168"
  symbolic s "P_OP_FSQRT" "u8" "192"
  symbolic s "WIRE_FSQRT" "u8" "188"
  discard <| find s "valid_sync_payload" true (.exactText
    "destination == 0 && result_type == |psi|::TY_UNIT && resource >= 1 &&
     resource <= 15 && secondary == 0 && immediate == 0")
  let rd ← find s "r_u16" true (.exactText
    "transition buf.len <= PSI_MAX_BYTES && buf.pos <= buf.len {
       true -> check_rem(buf), _ -> fail_r(buf) }")
  localBody rd "check_rem" "transition buf.len - buf.pos >= 2 && buf.pos <= 131070 {
    true -> do_r(buf), _ -> fail_r(buf) }"
  localBody rd "do_r"
    "let p: u64 = buf.pos; let b0: u16 = buf.bytes[p] as u16;
     let b1: u16 = buf.bytes[p + 1] as u16;
     buf.pos = p + 2; ReadU16 { ok: true, val: b0 | (b1 << 8) }"
  localBody rd "fail_r"
    "buf.err_code = PSI_ERR_TRUNCATED; buf.ok = false; ReadU16 { ok: false, val: 0 }"

def headerGuard (s : GuardSource.Scope) : Option Unit := do
  let entry ← find s "decode_psi_module" true (.exactText
    "transition decode_psi_module_core(buf, max_input_bytes, out) {
       true -> verify_eof(buf, out), _ -> false }")
  localBody entry "verify_eof" "transition buf.pos == buf.len { true -> true, _ -> fail_tr(buf, out) }"
  localBody entry "fail_tr"
    "buf.err_code = |pw_cod|::PSI_ERR_TRAILING; buf.ok = false;
     out.err_code = |pw_cod|::PSI_ERR_TRAILING; out.ok = false; false"
  let core ← find s "decode_psi_module_core" false (.exactText
    "|pw_cod|::reset_psi_module(out); buf.pos = 0;
     buf.err_code = |pw_cod|::PSI_ERR_NONE; buf.ok = false;
     transition {
       buf.len > max_input_bytes || buf.len > |pw_cod|::PSI_MAX_BYTES -> fail_d(buf, out, |pw_cod|::PSI_ERR_LIMIT),
       buf.len < 12 -> fail_d(buf, out, |pw_cod|::PSI_ERR_TRUNCATED),
       _ -> check_magic(buf, out) }")
  localBody core "fail_d" "buf.err_code = code; buf.ok = false; out.err_code = code; out.ok = false; false"
  localBody core "check_magic"
    "let m0: bool = buf.bytes[0] == 80 && buf.bytes[1] == 83 && buf.bytes[2] == 73 && buf.bytes[3] == 84;
     transition m0 { true -> check_magic_hi(buf, out), _ -> fail_d(buf, out, |pw_cod|::PSI_ERR_MAGIC) }"
  localBody core "check_magic_hi"
    "let m1: bool = buf.bytes[4] == 69 && buf.bytes[5] == 82 && buf.bytes[6] == 77 && buf.bytes[7] == 0;
     buf.pos = 8; transition m1 { true -> check_markers(buf, out), _ -> fail_d(buf, out, |pw_cod|::PSI_ERR_MAGIC) }"
  localBody core "check_markers"
    "let fmt: |pw_cod|::ReadU16 = |pw_cod|::r_u16(buf);
     let voc: |pw_cod|::ReadU16 = |pw_cod|::r_u16(buf);
     transition fmt.ok && voc.ok && fmt.val == |pw_cod|::PSI_FORMAT_MARKER &&
       (voc.val == |pw_cod|::PSI_VOCAB_MARKER || voc.val == |sync_wire|::VOCABULARY) {
       true -> { transition {
         !read_entry(buf, out) -> false,
         voc.val != |sync_wire|::vocabulary(out) -> fail_d(buf, out, |pw_cod|::PSI_ERR_VERSION),
         !|sync_wire|::supported(out) -> fail_d(buf, out, |pw_cod|::PSI_ERR_UNCHECKED),
         _ -> true } },
       _ -> fail_d(buf, out, |pw_cod|::PSI_ERR_VERSION) }"

def tagGuard (s : GuardSource.Scope) : Option Unit := do
  discard <| find s "encode_op_row" false (.ends
    "let valid_payload: bool = !|pw_cod|::is_sync_op(tag) || |pw_cod|::valid_sync_payload(dst, raw_rty, a0, a1, raw_imm);
     let h0_ok: bool = valid_payload && |pw_cod|::w_u64(out, oidx) && |pw_cod|::w_u8(out, 0);
     let h1_ok: bool = match h0_ok {
       true -> match dst > 0 {
         true -> |pw_cod|::w_u8(out, 1) && |pw_cod|::w_u64(out, dst) &&
           |pw_cod|::w_scalar_type(out, rty) && |pw_cod|::w_u64(out, 0),
         _ -> |pw_cod|::w_u8(out, 0) }, _ -> false };
     let wire_tag: u8 = match tag == |pw_cod|::P_OP_FSQRT {
       true -> |pw_cod|::WIRE_FSQRT, _ -> tag };
     let hdr_ok: bool = h1_ok && |pw_cod|::w_u8(out, wire_tag);
     transition hdr_ok { true -> emit_payload(m, tag, rty, a0, a1, imm, out), _ -> false }")
  let d ← find s "decode_op_row" true (.exactText
    "let oid: |pw_cod|::ReadU64 = |pw_cod|::r_u64(buf);
     let reach: |pw_cod|::ReadU8 = |pw_cod|::r_u8(buf);
     let rtag: |pw_cod|::ReadU8 = |pw_cod|::r_u8(buf);
     let canonical: bool = reach.val == 0 && oid.val > 0 && oid.val - 1 == m.op_count;
     transition {
       !(oid.ok && reach.ok && rtag.ok) -> false,
       reach.val > 1 -> fail_tag(buf),
       rtag.val == 0 -> read_op_tag(buf, m, 0, |psi|::TY_UNIT, canonical),
       rtag.val == 1 -> read_scalar_res(buf, m),
       _ -> fail_tag(buf) }")
  localBody d "read_scalar_res"
    "let vid: |pw_cod|::ReadU64 = |pw_cod|::r_u64(buf);
     let rty: |pw_cod|::ReadTy = r_scalar_type(buf);
     let qset: |pw_cod|::ReadU64 = |pw_cod|::r_u64(buf);
     transition vid.ok && rty.ok && qset.ok {
       true -> read_op_tag(buf, m, vid.val, rty.ty, false), _ -> false }"
  localBody d "read_op_tag"
    "let t: |pw_cod|::ReadU8 = |pw_cod|::r_u8(buf);
     transition {
       !t.ok -> false,
       t.val == |pw_cod|::P_OP_FSQRT -> fail_tag(buf),
       t.val == |pw_cod|::WIRE_FSQRT && dst > 0 && |psi|::is_float_type(rty) ->
         validate_op_tag(buf, m, dst, rty, |pw_cod|::P_OP_FSQRT),
       !sync_header && |pw_cod|::is_sync_op(t.val) -> fail_tag(buf),
       _ -> validate_op_tag(buf, m, dst, rty, t.val) }"
  localBody d "validate_op_tag"
    "transition |pw_cod|::is_valid_psi_op_tag(tag) {
       true -> check_op_cap(buf, m, dst, rty, tag), _ -> fail_tag(buf) }"
  localBody d "check_op_cap"
    "transition m.op_count < |pw_cod|::PSI_MAX_OPS - 1 {
       true -> read_payload(buf, m, dst, rty, tag), _ -> fail_lim(buf) }"
  localBody d "fail_tag" "buf.err_code = |pw_cod|::PSI_ERR_UNKNOWN_TAG; buf.ok = false; false"
  localBody d "read_generic"
    "let a0: |pw_cod|::ReadU64 = |pw_cod|::r_u64(buf);
     let a1: |pw_cod|::ReadU64 = |pw_cod|::r_u64(buf);
     let imm: |pw_cod|::ReadU64 = |pw_cod|::r_u64(buf);
     let susp: |pw_cod|::ReadU8 = |pw_cod|::r_u8(buf);
     let bad_act_tag: bool = tag == |pw_cod|::P_OP_OWNED_ACT &&
       (((imm.val >> 8) & 255) == 1 || ((imm.val >> 8) & 255) > 5);
     let bad_bobs: bool = tag == |pw_cod|::P_OP_BYTE_SEQ_PRED &&
       imm.val != 1 && imm.val != 2 && imm.val != 4 && imm.val != 8;
     let bad_bitop: bool = tag == |pw_cod|::P_OP_INT_BIT_OP && !|psi|::is_valid_int_bit_op(rty, imm.val);
     transition {
       !(a0.ok && a1.ok && imm.ok && susp.ok) -> false,
       |pw_cod|::is_sync_op(tag) && (susp.val != 0 ||
         !|pw_cod|::valid_sync_payload(dst, rty, a0.val, a1.val, imm.val)) -> fail_tag(buf),
       bad_act_tag || bad_bobs || bad_bitop -> fail_tag(buf),
       tag == |pw_cod|::P_OP_FSQRT && (!|psi|::is_float_type(rty) || dst == 0 || dst >= |psi|::MAX_VALS ||
         a0.val == 0 || a0.val >= |psi|::MAX_VALS || a1.val != 0 || imm.val != 0) -> fail_tag(buf),
       _ -> store_op(buf, m, dst, rty, tag, a0.val, a1.val, imm.val, 2, susp.val) }"

abbrev Parsed := List (String × GuardSource.Scope)

def parse (src : List Source) : Option Parsed :=
  [wire, host, exec, evalFile, codec].mapM fun path => do
    return (path, ← scope (← src.lookup path))

def checked (p : Parsed) (r : Route) : Bool :=
  ((p.lookup r.file).bind (checkRoute · r)).isSome

def project (p : Parsed) : Bool :=
  routes.all (checked p) &&
  ((p.lookup host).bind pendingGuard).isSome &&
  ((p.lookup exec).bind innerGuard).isSome &&
  ((p.lookup codec).bind codecGuard).isSome &&
  ((p.lookup wire).bind headerGuard).isSome &&
  ((p.lookup evalFile).bind tagGuard).isSome

-- The startup and loop entries are checked in PsiGuardSource.
def core : List Key :=
  [(startup, "start_with_program"), (loopFile, "resume"), (loopFile, "resume_until")]

def key (r : Route) : Key := (r.file, r.name)

theorem coverage : (core ++ routes.map key).Perm dispatch := by decide

def admit (files : List Source) : Bool := (parse files).any project

theorem reviewed {files : List Source} {report : Report}
    (catalog : GuardInventory.accept files = some report) (ok : admit files = true)
    {k : Key} (entry : k ∈ report.exports) (dispatching : k ∉ other) (outside : k ∉ core) :
    ∃ p, parse files = some p ∧ ∃ r ∈ routes, key r = k ∧ checked p r = true := by
  cases parsed : parse files with
  | none => simp [admit, parsed] at ok
  | some p =>
    refine ⟨p, rfl, ?_⟩
    have accepted : project p = true := by simpa [admit, parsed] using ok
    have listed := ((public_exact catalog k).mp entry).resolve_right dispatching
    have residual := (List.mem_append.mp (coverage.mem_iff.mpr listed)).resolve_left outside
    obtain ⟨r, mem, same⟩ := List.mem_map.mp residual
    have complete : routes.all (checked p) = true := by
      simp only [project, Bool.and_eq_true] at accepted
      exact accepted.1.1.1.1.1
    exact ⟨r, mem, same, List.all_eq_true.mp complete r mem⟩

-- Normalize only the successful paths, using the actual progress clauses
-- and opcode table. The other conditions may be arbitrarily permissive.
def delegated (program : GuardSource.Program) (m : Module)
    (aux build obs analysis : Bool) (i : Nat) : Gate → Bool
  | .launch => GuardSource.start program m aux obs analysis true
  | .untilHost => GuardSource.resume program m build .host obs analysis
  | .buildStep => GuardSource.resume program m build .buildRequests obs analysis
  | .resume => aux && GuardSource.evaluate program m
  | .provider | .indexed =>
    aux && decide (i > 0) && decide (i ≤ m.ops.toNat) && GuardSource.evaluate program m
  | .leaf => !(i == 0 || decide (i > m.ops.toNat) || !GuardSource.evaluate program m)

theorem gate_clear {m : Module} {aux build obs analysis : Bool} {i j : Nat} {r : Route}
    {src : GuardSource.Sources} {program : GuardSource.Program}
    (accepted : GuardSource.check src = some program)
    (passed : delegated program m aux build obs analysis i r.gate = true)
    (lo : 0 < j) (hi : j ≤ m.ops.toNat) :
    m.tag j ∈ program.tags ∧ RawGuard.sync (m.tag j) = false := by
  have ordinary : RawGuard.ordinary (GuardSource.bindTable program m) = true := by
    cases kind : r.gate <;> rw [kind] at passed
    · exact GuardSource.start_guarded accepted passed
    all_goals
      rw [← GuardSource.ordinary_matches accepted]
      by_cases h : GuardSource.evaluate program m = true
      · exact h
      simp [delegated, GuardSource.resume, h] at passed
  obtain ⟨_, _, good, clear⟩ := RawGuard.ordinary_live ordinary lo hi
  exact ⟨by simpa [GuardSource.bindTable] using good, clear⟩

theorem provider {m : Module} {aux build obs analysis : Bool} {i : Nat}
    (passed : RawGuard.gate m aux build obs analysis i .provider = true) :
    RawGuard.plain m i := by
  have ordinary := RawGuard.gate_ordinary passed
  simp [RawGuard.gate] at passed
  exact RawGuard.ordinary_live ordinary passed.1.1.2 passed.1.2

-- First-stage disambiguation before validate_op_tag. No claim that an
-- otherwise invalid payload will pass subsequent validation.
def sourceTag (t : UInt8) (dst : UInt64) (float canonical : Bool) : Option UInt8 :=
  if t = 192 then none
  else if t = 188 ∧ dst > 0 ∧ float then some 192
  else if !canonical && RawGuard.sync t then none
  else some t

theorem tag_exact (t : UInt8) (float : Bool) (h : RawGuard.sync t = true) :
    sourceTag t 0 float true = some t ∧ sourceTag t 0 float false = none ∧
    sourceTag 192 0 float true = none ∧ sourceTag 188 1 true false = some 192 := by
  have ne : t ≠ 192 := by
    intro bad
    subst t
    contradiction
  simp [sourceTag, ne, h]

def read16 (bytes : List UInt8) (i : Nat) : Option UInt16 := do
  let a ← bytes[i]?
  let b ← bytes[i+1]?
  return a.toUInt16 ||| (b.toUInt16 <<< 8)

def Header (bs : List UInt8) (m : Module) : Prop :=
  bs.take 8 = [80, 83, 73, 84, 69, 82, 77, 0] ∧
  read16 bs 8 = some 321 ∧ read16 bs 10 = some (RawGuard.vocabulary m) ∧
  (RawGuard.vocabulary m = 143 ∨ RawGuard.vocabulary m = 144)

private theorem low (a b : UInt8) : (a.toUInt16 ||| b.toUInt16 <<< 8).toUInt8 = a := by
  have h : (b.toUInt16 <<< 8).toUInt8 = 0 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftLeft_eq]
  simp [h]

theorem header {bs : List UInt8} {m : Module} (h : Header bs m) :
    bs[3]? = some 84 ∧ bs[10]? = some (RawGuard.vocabulary m).toUInt8 := by
  constructor
  · have head := congrArg (fun (xs : List UInt8) => xs[3]?) h.1
    simpa using head
  · have hv := h.2.2.1
    cases h₁ : bs[10]? with
    | none => simp [read16, h₁] at hv
    | some a =>
      cases h₂ : bs[11]? with
      | none => simp [read16, h₁, h₂] at hv
      | some b =>
        simp [read16, h₁, h₂] at hv
        rw [← hv, low]

#print axioms coverage
#print axioms reviewed
#print axioms gate_clear
#print axioms provider
#print axioms tag_exact
#print axioms header

end Omega.Synchronization.Psi.GuardResidual
