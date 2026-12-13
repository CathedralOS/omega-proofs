import PsiSelfProjection
import PsiGuardSource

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
    false, b == 0 || b > m.call_arg_count || m.call_arg_count >= |pw_cod|::PSI_MAX_CALL_ARGS -> false, a
    >= |psi|::MAX_CALL_ARGS || b >= |pw_cod|::PSI_MAX_CALL_ARGS -> false, ir.call_args[a] !=
    m.call_args[b] -> false, _ -> call_arguments(ir, m, a + 1, b + 1, count - 1) } }    machine payload(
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
  exactMachine children "fail_m" "machine fail_m(m: @mutable |pw_cod|::PsiModule, code: u8) -> bool {
    m.err_code = code; m.ok = false; false }"
  guard (children.imports.isEmpty && children.declarations.all fun entry =>
    entry.2.head? == some "machine" && entry.1 != "preserves_synchronization")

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

def main (args : List String) : IO Unit := do
  let [path, wire, evaluator] := args | throw (IO.userError "Expected classifier, publisher and evaluator")
  let some () := observation (← IO.FS.readFile evaluator) |
    throw (IO.userError "Unexpected saved observation evaluator")
  let some () := publication (← IO.FS.readFile wire) |
    throw (IO.userError "Unexpected Psi publication gate")
  let some p := parse (← IO.FS.readFile path) | throw (IO.userError "Unexpected classifier syntax")
  unless review p do throw (IO.userError "Classifier disagrees with reviewed projection")
  IO.println "Checked 256 source tags, 65536 wire tag/selector pairs and 256 terminators."
