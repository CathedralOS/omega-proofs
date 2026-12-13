import PsiSelfProjection
import PsiGuardInventory

open Omega.Synchronization.Compiler.SelfProjection
open Omega.Synchronization.Psi.GuardSource

private def byte (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (n < 256 && toString n == s)
  return n

private def interval : Tokens → Option (Nat × Nat)
  | ["op", "==", s] | [s] => do let n ← byte s; return (n, n)
  | ["op", "<=", hi] => do return (0, ← byte hi)
  | ["op", ">=", lo, "&&", "op", "<=", hi] => do return (← byte lo, ← byte hi)
  | _ => none

private def clause (literal : Bool) (row : Tokens) : Option Rule := do
  let [tests, [value]] := row.splitOn "->" | none
  let guards := tests.splitOn "||"
  if literal then guard (tests.length == 1 && value != "op")
  else guard (guards.all (fun g => g.head? == some "op"))
  let ranges ← guards.mapM interval
  let result ← if value == "op" then some none else some <$> byte value
  return ⟨ranges, result⟩

private def rules (literal : Bool) (tokens : Tokens) : Option (List Rule) := do
  let cases := tokens.splitOn ","
  guard (cases.getLast? == some ["_", "->", "255"])
  cases.dropLast.mapM (clause literal)

private def body (s : Scope) (name signature : String) : Option Tokens := do
  let ts ← s.declarations.lookup name
  let header ← lex ("public machine " ++ name ++ signature)
  guard (header.isPrefixOf ts && ["}", "}"].isSuffixOf ts)
  return (ts.drop header.length).dropLast.dropLast

private def exactMachine (s : Scope) (name text : String) : Option Unit := do
  let actual ← s.declarations.lookup name
  guard (actual == (← lex text))

-- Check both cursor moves, exhaustion and mismatch arms and the wrapper
-- that captures the pre-append count. The inner lowering remains untrusted.
private def publication (text : String) : Option Unit := do
  -- The evaluator also contains XOR in its floating-point helpers.
  -- Keep it as its own token without widening the raw v3 grammar.
  let code := String.intercalate "\n" ((text.splitOn "\n").map fun l => (l.splitOn "//").headD "")
  let pieces ← (code.splitOn "^").mapM lex
  let s ← parseScope (List.intercalate ["^"] pieces)
  guard (s.imports.contains (← lex "use {compiler_psi}/sync-executable/report.omg as sync_report;"))
  let decoder ← s.declarations.lookup "decode_op_row"
  let locals ← parseScope (decoder.dropLast.drop 2 |>.dropWhile (· != "machine"))
  exactMachine locals "commit_op"
    "machine commit_op( m: @mutable |pw_cod|::PsiModule, dst: u64, rty: u16, tag: u8, a0: u64, a1: u64,
    imm: u64 ) -> bool requires m.op_count < |pw_cod|::PSI_MAX_OPS - 1 { let oslot: u64 =
    m.op_count + 1; m.op_tag[oslot] = tag; m.op_source_boundary[oslot] = 0;
    m.op_build_request[oslot] = 0; m.op_native_provider_import[oslot] = 0; m.op_res_ty[oslot] =
    rty; m.op_dst[oslot] = dst; m.op_arg0[oslot] = a0; m.op_arg1[oslot] = a1; m.op_imm[oslot] =
    imm; m.synchronization = |sync_report|::observe(m.synchronization,
    |sync_report|::saved_tag(tag, imm)); m.op_count = oslot; true }"
  exactMachine locals "store_op" "machine store_op(
    buf: @mutable |pw_cod|::PsiBuffer, m: @mutable |pw_cod|::PsiModule, dst: u64, rty: u16,
    tag: u8, a0: u64, a1: u64, imm: u64, sk: u8, susp: u8) -> bool
    requires m.op_count < |pw_cod|::PSI_MAX_OPS - 1 {
      transition (sk == 1 || sk == 2) && susp == 0 {
        true -> commit_op(m, dst, rty, tag, a0, a1, imm), _ -> fail_tag(buf) } }"
  exactMachine locals "read_int_const" "machine read_int_const(
    buf: @mutable |pw_cod|::PsiBuffer, m: @mutable |pw_cod|::PsiModule, dst: u64, rty: u16,
    tag: u8) -> bool requires m.op_count < |pw_cod|::PSI_MAX_OPS - 1 {
      let sk: |pw_cod|::ReadU8 = |pw_cod|::r_u8(buf);
      let lo: |pw_cod|::ReadU64 = |pw_cod|::r_u64(buf);
      let hi: |pw_cod|::ReadU64 = |pw_cod|::r_u64(buf);
      let susp: |pw_cod|::ReadU8 = |pw_cod|::r_u8(buf);
      transition sk.ok && lo.ok && hi.ok && susp.ok {
        true -> store_op(buf, m, dst, rty, tag, 0, 0, lo.val, sk.val, susp.val), _ -> false } }"
  exactMachine s "service_spans"
    "machine service_spans( ir: @|psi|::TerminalMachine ) -> bool { ir.inst_count < |psi|::MAX_INSTS &&
    ir.block_count < |psi|::MAX_BLOCKS && visit(ir, ir.inst_count) machine visit( ir:
    @|psi|::TerminalMachine, i: u64 ) -> bool terminates by i { transition { i == 0 -> true, i >=
    |psi|::MAX_INSTS -> false, _ -> { let op: u8 = ir.insts[i].op; let service: bool = op ==
    |psi|::OP_IO_CALL || op == |psi|::OP_PROCESS_EXIT || op == |psi|::OP_CALL; transition {
    service && !unique_owner(ir, i, ir.block_count, false) -> false, _ -> visit(ir, i - 1) } } } }
    machine unique_owner( ir: @|psi|::TerminalMachine, i: u64, b: u64, found: bool ) -> bool
    terminates by b { transition { b == 0 -> found, b >= |psi|::MAX_BLOCKS -> false, _ -> { let
    block: |psi|::Block = ir.blocks[b]; let start: u64 = block.first_inst; let count: u64 =
    block.inst_count; transition { count == 0 -> unique_owner(ir, i, b - 1, found), start == 0 ||
    start > ir.inst_count || count > ir.inst_count - start + 1 -> false, start <= i && i - start <
    count && found -> false, start <= i && i - start < count -> unique_owner(ir, i, b - 1, true),
    _ -> unique_owner(ir, i, b - 1, found) } } } } }"
  exactMachine s "service_link"
    "machine service_link( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, m:
    @|pw_cod|::PsiModule, block: u64, i: u64, previous: u64 ) -> bool requires i <
    |psi|::MAX_INSTS, block < |pw_cod|::PSI_MAX_BLKS { let inst: |psi|::Inst = ir.insts[i]; let j:
    u64 = m.op_count; let exiting: bool = m.blk_term_tag[block] == |pw_cod|::P_TERM_EXIT;
    transition { inst.op == |psi|::OP_PROCESS_EXIT -> { exiting && m.blk_term_arg0[block] ==
    inst.arg0 && j == previous }, exiting || j < previous || j >= |pw_cod|::PSI_MAX_OPS -> { false
    }, j == previous -> { inst.op != |psi|::OP_IO_CALL && inst.op != |psi|::OP_CALL }, j !=
    previous + 1 -> { false }, _ -> operation(prog, ir, m, i, j) } machine operation( prog:
    @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, m: @|pw_cod|::PsiModule, i: u64, j: u64 )
    -> bool requires i < |psi|::MAX_INSTS, j < |pw_cod|::PSI_MAX_OPS { let inst: |psi|::Inst =
    ir.insts[i]; let tag: u8 = m.op_tag[j]; let slot: u64 = m.op_source_boundary[j] as u64; let
    call: bool = tag == |pw_cod|::P_OP_CALL || tag == |pw_cod|::P_OP_CALL_UNIT; transition {
    m.op_build_request[j] != 0 || m.op_native_provider_import[j] != 0 -> { false }, (inst.op ==
    |psi|::OP_CALL) != call || tag == |pw_cod|::P_OP_BOUND_CALL -> { false }, call -> {
    binding(prog, ir.inst_contract[i], inst.arg0, slot) }, slot != 0 -> { false }, inst.op !=
    |psi|::OP_IO_CALL -> { tag != |pw_cod|::P_OP_IO_CALL }, _ -> { tag == |pw_cod|::P_OP_IO_CALL
    && inst.dst == m.op_dst[j] && inst.arg0 == m.op_arg0[j] && inst.arg1 == m.op_arg1[j] &&
    io_selector( prog, ir, inst.arg0, inst.imm, m.op_imm[j] ) } } } machine io_selector( prog:
    @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, arg: u64, selector: u64, saved: u64 ) ->
    bool { match { selector == 0 || selector > |psi|::IO_CONSOLE_READ_LINE -> false, selector !=
    |psi|::IO_CONSOLE_WRITE -> selector == saved, arg == 0 || arg > ir.val_count || arg >=
    |psi|::MAX_VALS -> false, |pw_cod|::strip_ir_domains(prog, ir.vals[arg].type_id) ==
    |psi|::TY_SLICE -> saved == selector, _ -> saved == (selector | 65536u64) } } machine binding(
    prog: @|pops|::ProgramArena, contract: u64, target: u64, slot: u64 ) -> bool { let
    requirement: u64 = match contract == 0 { true -> { target }, _ -> contract }; match {
    requirement == 0 || requirement > prog.decl_count || requirement >= |arena|::MAX_DECLS -> {
    contract == 0 && slot == 0 }, (prog.decls[requirement].flags & |arena|::FLAG_BOUNDARY_OP) != 0
    -> { slot == requirement }, _ -> { slot == 0 } } } }"
  exactMachine s "preserves_synchronization"
    "machine preserves_synchronization( ir: @|psi|::TerminalMachine, m: @|pw_cod|::PsiModule, base: u64 )
    -> bool { ir.inst_count < |psi|::MAX_INSTS && base <= m.op_count && m.op_count <
    |pw_cod|::PSI_MAX_OPS && compare(ir, m, base, ir.inst_count, m.op_count)  machine compare( ir:
    @|psi|::TerminalMachine, m: @|pw_cod|::PsiModule, base: u64, i: u64, j: u64 ) -> bool requires i <
    |psi|::MAX_INSTS, j < |pw_cod|::PSI_MAX_OPS, base <= j terminates by i + j { let inst: |psi|::Inst =
    ir.insts[i]; let source: u8 = match inst.op { |psi|::OP_CALL -> 13, _ ->
    |sync_report|::source_effect(inst.op, inst.imm) }; let saved: u8 = match m.op_tag[j] {
    |pw_cod|::P_OP_CALL -> 13, |pw_cod|::P_OP_CALL_UNIT -> 13, |pw_cod|::P_OP_BOUND_CALL -> 255, _ ->
    |sync_report|::saved_tag(m.op_tag[j], m.op_imm[j]) }; transition { i == 0 && j == base -> true, i >
    0 && source == 255 || j > base && saved == 255 -> false, i > 0 && !|sync_report|::tracked(source) ->
    compare(ir, m, base, i - 1, j), j > base && !|sync_report|::tracked(saved) -> compare(ir, m, base,
    i, j - 1), i == 0 || j == base || source != saved -> false, (ir.inst_flags[i] & |psi|::INST_ERASED)
    != 0 -> false, inst.dst != m.op_dst[j] || inst.arg0 != m.op_arg0[j] -> false, source == 13 &&
    (inst.dst > 0) != (m.op_tag[j] == |pw_cod|::P_OP_CALL) -> false, !arguments(ir, m, source,
    inst.arg1, m.op_arg1[j], inst.imm) -> false, !payload(source, inst.imm, m.op_imm[j]) -> false, _ ->
    compare(ir, m, base, i - 1, j - 1) } }   machine arguments( ir: @|psi|::TerminalMachine, m:
    @|pw_cod|::PsiModule, tag: u8, a: u64, b: u64, count: u64 ) -> bool { match { tag == 13 ->
    call_arguments(ir, m, a, b, count), tag != 74 -> a == b, a == 0 || a >= ir.call_arg_count ||
    ir.call_arg_count >= |psi|::MAX_CALL_ARGS -> false, b == 0 || b >= m.call_arg_count ||
    m.call_arg_count >= |pw_cod|::PSI_MAX_CALL_ARGS -> false, _ -> ir.call_args[a] == m.call_args[b] &&
    ir.call_args[a + 1] == m.call_args[b + 1] } } machine call_arguments( ir: @|psi|::TerminalMachine,
    m: @|pw_cod|::PsiModule, a: u64, b: u64, count: u64 ) -> bool terminates by count { transition {
    count == 0 -> true, a == 0 || a > ir.call_arg_count || ir.call_arg_count >= |psi|::MAX_CALL_ARGS ->
    false, b == 0 || b > m.call_arg_count || m.call_arg_count >= |pw_cod|::PSI_MAX_CALL_ARGS -> false,
    ir.call_args[a] !=
    m.call_args[b] -> false, _ -> call_arguments(ir, m, a + 1, b + 1, count - 1) } } machine payload(
    tag: u8, source: u64, wire: u64 ) -> bool { match { tag == 74 && ((wire >> 8) & 15) != 5 -> false,
    tag == 74 || tag == 75 -> (source & 15) == (wire & 255) && ((source >> 4) & 15) == ((wire >> 12) &
    15), tag >= 71 && tag <= 73 -> (source & 255) == (wire & 255), _ -> source == wire } } }"
  let actual ← s.declarations.lookup "append_checked_ir_to_psi"
  let (sig, body) := actual.dropLast.span (· != "{")
  let (gate, locals) := body.span (· != "machine")
  guard (sig ++ gate == (← lex "public machine append_checked_ir_to_psi( prog: @|pops|::ProgramArena, ir:
    @|psi|::TerminalMachine, cs: @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule ) -> bool { let
    base: u64 = m.op_count; transition { m.build_invocation -> false, ir.ok &&
    |evidence|::publishable(prog, ir, cs) && (m.machine_count == 0 || m.progress_root ==
    cs.replay_root) -> { let emitted: bool = check_cap(prog, ir, cs, m); transition { !emitted ->
    false, preserves_synchronization(ir, m, base) -> true, _ -> fail_m(m,
    |pw_cod|::PSI_ERR_UNCHECKED) } }, _ -> fail_m(m, |pw_cod|::PSI_ERR_UNCHECKED) }"))
  let children ← parseScope locals
  exactMachine children "check_cap"
    "machine check_cap( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, cs:
    @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule ) -> bool { transition {
    !sync_compatible(ir, ir.inst_count) || !service_spans(ir) -> fail_m(m,
    |pw_cod|::PSI_ERR_UNCHECKED), m.machine_count < |pw_cod|::PSI_MAX_MACHINES - 1 && m.blk_count
    < |pw_cod|::PSI_MAX_BLKS - 1 && ir.decl_id > 0 -> check_order(prog, ir, cs, m), _ -> fail_m(m,
    |pw_cod|::PSI_ERR_LIMIT) } }"
  exactMachine children "walk_blks"
    "machine walk_blks( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, cs:
    @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule, bi: u64 ) -> bool requires bi <=
    |psi|::MAX_BLOCKS terminates by 3 * (|psi|::MAX_BLOCKS - bi) + 2 { transition bi <=
    ir.block_count && bi < |psi|::MAX_BLOCKS { true -> step_blk(prog, ir, cs, m, bi), _ ->
    finish_m(m) } }"
  exactMachine children "step_blk"
    "machine step_blk( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, cs:
    @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule, bi: u64 ) -> bool requires bi <
    |psi|::MAX_BLOCKS terminates by 3 * (|psi|::MAX_BLOCKS - bi) + 1 { transition m.blk_count <
    |pw_cod|::PSI_MAX_BLKS - 1 && m.op_count < |pw_cod|::PSI_MAX_OPS { true -> emit_blk(prog, ir,
    cs, m, bi), _ -> fail_m(m, |pw_cod|::PSI_ERR_LIMIT) } }"
  exactMachine children "emit_blk"
    "machine emit_blk( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, cs:
    @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule, bi: u64 ) -> bool requires bi <
    |psi|::MAX_BLOCKS, m.blk_count < |pw_cod|::PSI_MAX_BLKS - 1, m.op_count <
    |pw_cod|::PSI_MAX_OPS terminates by 3 * (|psi|::MAX_BLOCKS - bi) { let b: |psi|::Block =
    ir.blocks[bi]; let bslot: u64 = m.blk_count + 1; let first_op: u64 = m.op_count + 1;
    m.blk_ids[bslot] = bi; m.blk_first_op[bslot] = first_op; m.blk_op_count[bslot] = 0;
    m.blk_term_tag[bslot] = |pw_cod|::P_TERM_CRASH; m.blk_term_arg0[bslot] = 0;
    m.blk_term_arg1[bslot] = 0; m.blk_term_arg2[bslot] = 0; m.blk_count = bslot; let ok: bool =
    copy_blk_insts(prog, ir, cs, m, bslot, b.first_inst, b.inst_count); transition ok { true -> {
    m.synchronization = |sync_report|::observe(m.synchronization,
    |sync_report|::saved_terminator(m.blk_term_tag[bslot])); walk_blks(prog, ir, cs, m, bi + 1) },
    _ -> false } }"
  exactMachine children "copy_blk_insts"
    "machine copy_blk_insts( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, cs:
    @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule, bslot: u64, first_i: u64, cnt: u64 ) ->
    bool requires bslot < |pw_cod|::PSI_MAX_BLKS { walk_i(prog, ir, cs, m, bslot, first_i, cnt, 0)
    machine walk_i( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, cs:
    @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule, bslot: u64, first_i: u64, cnt: u64, off:
    u64 ) -> bool requires bslot < |pw_cod|::PSI_MAX_BLKS, off <= |psi|::MAX_INSTS terminates by 3
    * (|psi|::MAX_INSTS - off) + 2 { transition first_i < |psi|::MAX_INSTS && off < cnt &&
    m.blk_term_tag[bslot] != |pw_cod|::P_TERM_EXIT { true -> check_i(prog, ir, cs, m, bslot,
    first_i, cnt, off), _ -> true } } machine check_i( prog: @|pops|::ProgramArena, ir:
    @|psi|::TerminalMachine, cs: @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule, bslot: u64,
    first_i: u64, cnt: u64, off: u64 ) -> bool requires bslot < |pw_cod|::PSI_MAX_BLKS, first_i <
    |psi|::MAX_INSTS, off <= |psi|::MAX_INSTS terminates by 3 * (|psi|::MAX_INSTS - off) + 1 {
    transition off < |psi|::MAX_INSTS && off < |psi|::MAX_INSTS - first_i { true -> step_i(prog,
    ir, cs, m, bslot, first_i, cnt, off), _ -> true } } machine step_i( prog:
    @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, cs: @|chk|::CheckState, m: @mutable
    |pw_cod|::PsiModule, bslot: u64, first_i: u64, cnt: u64, off: u64 ) -> bool requires bslot <
    |pw_cod|::PSI_MAX_BLKS, first_i < |psi|::MAX_INSTS, off < |psi|::MAX_INSTS, off <
    |psi|::MAX_INSTS - first_i terminates by 3 * (|psi|::MAX_INSTS - off) { transition
    process_one_inst(prog, ir, cs, m, bslot, first_i + off, off + 2 == cnt) { true -> walk_i(prog,
    ir, cs, m, bslot, first_i, cnt, off + 1), _ -> false } } }"
  exactMachine children "process_one_inst"
    "machine process_one_inst( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, cs:
    @|chk|::CheckState, m: @mutable |pw_cod|::PsiModule, bslot: u64, idx: u64, penultimate: bool )
    -> bool requires bslot < |pw_cod|::PSI_MAX_BLKS, idx < |psi|::MAX_INSTS { let flags: u8 =
    ir.inst_flags[idx]; let inst: |psi|::Inst = ir.insts[idx]; transition { idx == 0 || idx >
    ir.inst_count -> fail_m(m, |pw_cod|::PSI_ERR_UNCHECKED), (flags & |psi|::INST_ERASED) != 0 &&
    inst.op >= |psi|::OP_LOCK_ACQUIRE && inst.op <= |psi|::OP_LOCK_TRY -> fail_m(m,
    |pw_cod|::PSI_ERR_UNCHECKED), (flags & |psi|::INST_ERASED) != 0 -> match inst.op {
    |psi|::OP_IO_CALL -> fail_m(m, |pw_cod|::PSI_ERR_UNCHECKED), |psi|::OP_PROCESS_EXIT -> match
    penultimate && idx < ir.inst_count && idx < |psi|::MAX_INSTS - 1 { true -> match ir.insts[idx
    + 1].op == |psi|::OP_UNREACHABLE && (ir.inst_flags[idx + 1] & |psi|::INST_ERASED) == 0 { true
    -> true, _ -> fail_m(m, |pw_cod|::PSI_ERR_UNCHECKED) }, _ -> fail_m(m,
    |pw_cod|::PSI_ERR_UNCHECKED) }, 12 -> set_jmp(m, bslot, inst), 11 -> { m.blk_term_tag[bslot] =
    |pw_cod|::P_TERM_JUMP; m.blk_term_arg0[bslot] = inst.imm; true }, _ -> true }, _ -> { let
    previous: u64 = m.op_count; let ok: bool = handle_inst(prog, ir, cs, m, bslot, inst); let
    emitted: u64 = m.op_count; match ok && emitted > previous && emitted < |pw_cod|::PSI_MAX_OPS {
    true -> { m.op_source_boundary[emitted] = source_boundary(prog, ir, idx);
    m.op_build_request[emitted] = 0; m.op_native_provider_import[emitted] = 0; let
    field_info_selector: u64 = match (inst.op == |psi|::OP_FIELD_READ && inst.arg0 <
    |psi|::MAX_PLACES && ir.places[inst.arg0].type_id == |psi|::TY_FIELD_INFO) || (inst.op ==
    |psi|::OP_DEREF_FIELD_READ && inst.arg0 < |psi|::MAX_PLACES && ir.places[inst.arg0].elem_type
    == |psi|::TY_FIELD_INFO) { true -> ir.inst_field_idx[idx] as u64, _ -> 0 }; match
    field_info_selector { |psi|::FIELD_INFO_DECLARATION_POSITION -> { m.op_res_ty[emitted] =
    |psi|::TY_U32; }, |psi|::FIELD_INFO_IS_ERASED -> { m.op_imm[emitted] = 4; }, _ -> { } }; }, _
    -> { } }; transition { !ok -> false, service_link(prog, ir, m, bslot, idx, previous) -> true,
    _ -> fail_m(m, |pw_cod|::PSI_ERR_UNCHECKED) } } } }"
  exactMachine children "source_boundary"
    "machine source_boundary( prog: @|pops|::ProgramArena, ir: @|psi|::TerminalMachine, idx: u64 ) ->
    u16 requires idx < |psi|::MAX_INSTS { let requirement: u64 = match ir.inst_contract[idx] > 0 {
    true -> ir.inst_contract[idx], _ -> ir.insts[idx].arg0 }; match ir.insts[idx].op ==
    |psi|::OP_CALL && requirement > 0 && requirement <= prog.decl_count && requirement <
    |arena|::MAX_DECLS { true -> match (prog.decls[requirement].flags & |arena|::FLAG_BOUNDARY_OP)
    != 0 { true -> requirement as u16, _ -> 0 }, _ -> 0 } }"
  exactMachine children "fail_m" "machine fail_m(m: @mutable |pw_cod|::PsiModule, code: u8) -> bool {
    m.err_code = code; m.ok = false; false }"
  guard (children.imports.isEmpty && children.declarations.all fun entry =>
    entry.2.head? == some "machine" && entry.1 != "preserves_synchronization" && entry.1 != "service_link" && entry.1 != "service_spans")

private def parse (text : String) : Option Projection := do
  let s ← parseScope (← lex text)
  exactMachine s "source_effect" "public machine source_effect( op: u8, imm: u64 ) -> u8 { match { op == 124 -> saved_tag(131,
    imm), op == 123 -> saved_tag(183, imm), _ -> source_tag(op) } }"
  exactMachine s "executable_tag" "public machine executable_tag( tag: u8 ) -> bool {
    tag == 0 || tag == 38 || tag >= 71 && tag <= 76 || tag >= 121 && tag <= 126 || tag == 135 }"
  exactMachine s "tracked" "public machine tracked( tag: u8 ) -> bool { tag == 13 || tag >= 71 && tag <= 76 || tag >= 121 && tag <= 126
    || tag == 147 || tag == 148 || tag >= 170 && tag <= 176 }"
  let compiler ← rules false (← body s "source_tag" "(op: u8) -> u8 { match {")
  let term ← rules true (← body s "saved_terminator" "(tag: u8) -> u8 { match tag {")
  let ts ← body s "saved_tag" "(op: u8, imm: u64) -> u8 {
    let event: u64 = (imm >> 8) & 15;
    let activation: u64 = (imm >> 8) & 255;
    let control: u64 = match imm < 256 { true -> imm, _ -> 255 };
    match { op == 131 -> match activation {"
  let [activation, control, atomic, "," :: outside] := ts.splitOn "}" | none
  let ctl ← lex ", op == 183 -> match control {"
  let evt ← lex ", op == 93 -> match event {"
  guard (ctl.isPrefixOf control && evt.isPrefixOf atomic)
  return ⟨compiler, ← rules false outside, ← rules true (atomic.drop evt.length),
          ← rules true activation, ← rules true (control.drop ctl.length), term⟩

-- The saved exception is a literal instruction, not a whole effect
-- category. Read the complete top-level arm, including its continuation.
private def observation (src : String) : Option Unit := do
  let [_, rest] := src.splitOn "\n    machine eval_hi(" | none
  let [body, _] := rest.splitOn "\n    machine atomic(" | none
  let ts ← lex body
  let signature ← lex "m: @|pw_cod|::PsiModule, st: @mutable |pw_cod|::PsiExecState, f: u64,
    tag: u8, rty: u16, dst: u64, a0: u64, a1: u64, imm: u64, v0: u64, v1: u64, v2: u64, pv: u64
    ) -> bool requires f < |pw_cod|::PSI_MAX_FRAMES { transition"
  guard (signature.isPrefixOf ts)
  let cases := ts.drop signature.length
  guard (["tag", "{"].isPrefixOf cases && ["}", "}"].isSuffixOf cases)
  let mut stack : Tokens := []
  let mut arm : Tokens := []
  let mut rows : List Tokens := []
  for t in ((cases.drop 2).dropLast.dropLast ++ [","]) do
    if t == "," && stack.isEmpty then
      rows := arm.reverse :: rows
      arm := []
    else
      if let some close := [("(", ")"), ("[", "]"), ("{", "}")].lookup t then
        stack := close :: stack
      else if [")", "]", "}"].contains t then
        guard (stack.head? == some t)
        stack := stack.drop 1
      arm := t :: arm
  guard (stack.isEmpty && rows.head? == some ["_", "->", "false"])
  guard ((rows.filter fun r => r.head? == some "126") == [["126", "->", "true"]])
  for row in rows.drop 1 do
    unless ["|", "pw_cod", "|", "::", "P_OP_FSQRT", "->"].isPrefixOf row do
      let k :: "->" :: _ := row | none
      guard (k.toNat?.map toString == some k)

private def constants (root : System.FilePath) : IO Unit := do
  let check := fun (path : String) (expected : List (String × String × String)) => do
    let some ts := Omega.Synchronization.Psi.GuardInventory.tokenize (← IO.FS.readFile (root / path))
      | throw (IO.userError s!"Cannot tokenize {path}")
    let some s := parseScope ts | throw (IO.userError s!"Cannot parse {path}")
    for (name, ty, value) in expected do
      let some actual := s.declarations.lookup name | throw (IO.userError s!"Missing {name}")
      unless Omega.Synchronization.Psi.GuardInventory.tokenize s!"public const {name}: {ty} = {value};" == some actual do
        throw (IO.userError s!"Unreviewed service constant {name}")
  check "compiler/psi/psi.omg" [("OP_CALL","u8","13"),("OP_IO_CALL","u8","38"),
    ("OP_RETURN","u8","6"), ("TY_UNIT","u16","1"),
    ("OP_PROCESS_EXIT","u8","58"),("INST_ERASED","u8","1"),("OP_UNREACHABLE","u8","47"),
    ("MAX_BLOCKS","u64","512"), ("MAX_INSTS","u64","1024"), ("MAX_VALS","u64","1024"), ("TY_SLICE","u16","10"),
    ("IO_CONSOLE_WRITE","u64","6"), ("IO_ERROR_WRITE_LINE","u64","21"),
    ("IO_CONSOLE_READ_BYTE","u64","22"), ("IO_CONSOLE_READ_LINE","u64","23")]
  check "compiler/foundation/program_tables.omg" [("MAX_DECLS","u64","4096"),
    ("FLAG_BOUNDARY_OP","u8","64")]
  check "compiler/foundation/program.omg" [("MAX_DECLS","u64","|ptab|::MAX_DECLS"),
    ("FLAG_BOUNDARY_OP","u8","|ptab|::FLAG_BOUNDARY_OP")]
  check "interpreter/psi_wire_codec.omg" [("P_TERM_EXIT","u8","17"),("PSI_MAX_OPS","u64","4096")]

def main (args : List String) : IO Unit := do
  if let ["--constants", root] := args then
    constants root
    IO.println "Checked the self-host service and exit constants."
    return
  let [path, wire, evaluator] := args | throw (IO.userError "Expected classifier, publisher and evaluator")
  let some () := observation (← IO.FS.readFile evaluator) |
    throw (IO.userError "Unexpected saved observation evaluator")
  let some () := publication (← IO.FS.readFile wire) |
    throw (IO.userError "Unexpected Psi publication gate")
  let some p := parse (← IO.FS.readFile path) | throw (IO.userError "Unexpected classifier syntax")
  unless review p do throw (IO.userError "Classifier disagrees with reviewed projection")
  IO.println "Checked 256 source tags, 65536 wire tag/selector pairs and 256 terminators."
