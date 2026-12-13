import PsiGuardSource
import PsiRequestProduct

open Omega.Synchronization.Psi.GuardSource

-- Require a final, unconditional check of precisely the buffer and value
-- being returned. Allow the emitter to change its individual writes.
private def checks (s : Scope) (name start finish : String) : Option Unit := do
  let decl ← s.declarations.lookup name
  guard ((← lex start).isPrefixOf decl && (← lex finish).isSuffixOf decl)
  let [_, writes] := decl.splitOn "{" | none
  for part in (writes.splitOn "&&").dropLast do
    let writer :: "(" :: "out" :: "," :: args := part | none
    guard (["begin_product", "w_u8", "w_u16", "w_u32", "w_u64"].contains writer)
    guard (args.all fun t => t == ")" || t == "," || t == "val" || t == "as" || t == "u64" ||
      t.toNat?.isSome)

private def read (text : String) : Option Unit := do
  let [preludeText, _] := text.splitOn "// --- Lightweight Omega parser" | none
  let s ← parseScope (← lex preludeText)
  for line in ["use {omega_interpreter}/psi_wire.omg;",
      "use {omega_interpreter}/psi_wire_codec.omg as codec;", "use {compiler_psi}/psi.omg;"] do
    guard (s.imports.contains (← lex line))
  checks s "emit_unit_psi" "public machine emit_unit_psi(out: @mutable ArtifactBuffer) -> bool {"
    "&& admitted(out, false, 0) }"
  checks s "emit_u8_const_psi"
    "public machine emit_u8_const_psi(val: u8, out: @mutable ArtifactBuffer) -> bool {"
    "&& admitted(out, true, val) }"
  let gate ← s.declarations.lookup "admitted"
  let (body, helpers) := (gate.dropLast.drop 2).span (· != "machine")
  let expected ← lex "public machine admitted(product: @ArtifactBuffer, has_value: bool,
    value: u8) -> bool { mutable bytes: |codec|::PsiBuffer; mutable program: |codec|::PsiModule;
    copy(product, @mutable bytes, 0);
    bytes.len == product.len && |psi_wire|::decode_psi_module(@mutable bytes,
    |codec|::PSI_MAX_BYTES, @mutable program) && program.entry_machine_id == 1 &&
    program.machine_count == 1 && program.machine_ids[1] == 1 &&
    program.machine_param_count[1] == 0 && program.blk_count == 1 && program.blk_ids[1] == 1 &&
    program.synchronization.obligations == 0 && program.synchronization.first_row == 0 &&
    program.synchronization.first_tag == 0 && match has_value {
      true -> program.synchronization.rows == 2 && program.op_count == 1 &&
        program.machine_ret_ty[1] == |psi|::TY_U8 && program.op_tag[1] == |codec|::P_OP_INT_CONST &&
        program.op_res_ty[1] == |psi|::TY_U8 && program.op_dst[1] == 1 &&
        program.op_imm[1] == value as u64 && program.blk_term_tag[1] == |codec|::P_TERM_RETURN &&
        program.blk_term_arg0[1] == 1,
      _ -> program.synchronization.rows == 1 && program.op_count == 0 &&
        program.machine_ret_ty[1] == |psi|::TY_UNIT &&
        program.blk_term_tag[1] == |codec|::P_TERM_RETURN_UNIT }"
  guard (gate.take 2 ++ body == expected)
  let copy ← lex "machine copy(src: @ArtifactBuffer, dst: @mutable |codec|::PsiBuffer, i: u64)
    requires i <= ARTIFACT_CAP terminates by 2 * (ARTIFACT_CAP - i) + 1 {
    transition i < src.len && i < ARTIFACT_CAP {
      true -> step(src, dst, i), _ -> done(dst, i) } }
    machine step(src: @ArtifactBuffer, dst: @mutable |codec|::PsiBuffer, i: u64)
      requires i < ARTIFACT_CAP terminates by 2 * (ARTIFACT_CAP - i) {
      dst.bytes[i] = src.bytes[i]; transition { _ -> copy(src, dst, i + 1) } }
    machine done(dst: @mutable |codec|::PsiBuffer, i: u64) { dst.len = i; }"
  guard (helpers == copy)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the OCREQ emitter")
  let some () := read (← IO.FS.readFile path) |
    throw (IO.userError "Unexpected OCREQ admission syntax")
  IO.println "Checked both OCREQ publication paths, copy and admission."
