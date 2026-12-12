import PsiCompilerTargets
open Omega.Synchronization.Psi
open GuardInventory (tokenize)

-- Parse complete declarations, then pin the outer dispatch including
-- the refusal arm. Local continuations past that arm remain opaque.
private def readScope (p : System.FilePath) : IO GuardSource.Scope := do
  let some ts := tokenize (← IO.FS.readFile p) | throw (IO.userError s!"lex {p}")
  let some scope := GuardSource.parseScope ts | throw (IO.userError s!"parse {p}")
  return scope

private def matchTokens (label : String) (actual : List String) (expected : String) : IO Unit := do
  unless tokenize expected == some actual do
    throw (IO.userError s!"Changed target guard {label}")

private def row (s : GuardSource.Scope) (name : String) : IO (List String) := do
  let some r := s.declarations.lookup name | throw (IO.userError s!"Missing {name}")
  return r

private def check (s : GuardSource.Scope) (name expected : String) (full := false) : IO Unit := do
  let r ← row s name
  unless ["public", "machine", name, "("].isPrefixOf r do throw (IO.userError name)
  let body := ((r.dropLast.dropWhile (· != "{")).drop 1)
  matchTokens name (if full then body else body.takeWhile (· != "machine")) expected

private def targetFile (p : System.FilePath) : IO GuardSource.Scope := do
  let s ← readScope p
  let bound := s.imports.filter (fun ts => ["as", "evidence", ";"].isSuffixOf ts)
  let [binding] := bound | throw (IO.userError s!"Changed evidence alias in {p}")
  matchTokens "evidence" binding "use {compiler_psi}/progress_evidence.omg as evidence;"
  return s

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Expected Omega checkout")
  let root := System.FilePath.mk dir / "source/subsystems/compiler"
  let vocabulary ← readScope (root / "psi/psi.omg")
  matchTokens "capacity" (← row vocabulary "MAX_INSTS") "public const MAX_INSTS: u64 = 1024;"
  let groups := [
    (71, ["ATOMIC_LOAD", "ATOMIC_STORE", "ATOMIC_SWAP", "ATOMIC_CAS", "ATOMIC_RMW", "ATOMIC_FENCE"]),
    (121, ["PARK", "TASK_START", "TASK_CONTROL", "ACT_OP", "ACT_CLAIM", "ACT_RELEASE"]),
    (147, ["IRQ_MASK", "IRQ_ACK"]),
    (170, ["LOCK_ACQUIRE", "LOCK_RELEASE", "SIGNAL_COMPLETE", "SIGNAL_WAIT", "SYNC_CALLBACK",
      "IRQ_LOCK_USE", "LOCK_TRY"])]
  for (first, names) in groups do
    for suffix in names, i in [:names.length] do
      let name := "OP_" ++ suffix
      matchTokens name (← row vocabulary name) s!"public const {name}: u8 = {first+i};"
  let proof ← readScope (root / "psi/progress_evidence.omg")
  unless proof.imports.contains ["use", "psi", ".", "omg", ";"] do
    throw (IO.userError "Changed Psi binding")
  check proof "target_rows" "ordinary(ir, ir.inst_count)
    machine ordinary(ir: @|psi|::TerminalMachine, i: u64) -> bool terminates by i {
      transition {
        i == 0 -> true,
        i >= |psi|::MAX_INSTS -> false,
        ir.insts[i].op >= |psi|::OP_LOCK_ACQUIRE && ir.insts[i].op <= |psi|::OP_LOCK_TRY -> false,
        _ -> ordinary(ir, i - 1)
      }
    }" true
  check proof "target_publishable" "target_rows(ir) && publishable(prog, ir, cs)" true
  let pipeline := root / "psi-to-native/pipeline"
  let admit ← targetFile (pipeline / "00_admit/00_published-psi-to-target-program/admit.omg")
  check admit "admit_target_program" "transition !ir.ok || !|evidence|::target_publishable(prog, ir, cs) {
    true -> fail_hdr(|tp|::NATIVE_ERR_UNCHECKED, target), _ -> check_body(target, prog, ir) }"
  let emit := pipeline / "03_emit/05_machine-program-to-verified-image"
  let x64 ← targetFile (emit / "emit.omg")
  let arm ← targetFile (emit / "emit_arm64.omg")
  let wasm ← targetFile (emit / "wasm/lower_wasm.omg")
  let gate := "ir.ok && |evidence|::target_publishable(prog, ir, cs) &&
    |obuf|::accepts_progress_root(out, cs.replay_root) && "
  let x := "ir.place_count <= |psi|::MAX_PLACES && ir.val_count <= |psi|::MAX_VALS &&
    ir.block_count > 0 && ir.block_count < |psi|::MAX_BLOCKS &&
    (abi == |obuf|::ABI_WIN64 || |xops|::is_sysv_abi(abi))"
  let a := "(abi == ABI_AAPCS64 || abi == ABI_WIN_ARM64 || abi == ABI_MACOS_ARM64)"
  let extend := " && |evidence|::extend_assembly(prog, ir, cs, !out.progress_bound, @mutable out.progress)"
  let commit := "{ true -> { |obuf|::bind_progress_root(out, cs.replay_root); "
  check x64 "emit_x64_append_plan" ("transition " ++ gate ++ x ++
    "{ true -> check_and_plan(prog, ir, cs, abi, plan, out), _ -> false }")
  check x64 "emit_x64_with_ready_plan" ("transition out.scoped_entry == 0 && " ++ gate ++ x ++
    extend ++ commit ++ "record_decl(prog, ir, abi, plan, out) }, _ -> false }")
  check arm "emit_arm64_append_plan" ("transition " ++ gate ++ a ++
    " && ir.place_count < 128 && ir.val_count < 1024 {
      true -> run_plan_and_emit(prog, ir, cs, abi, plan, out), _ -> { out.ok = false; false } }")
  check arm "emit_arm64_with_ready_plan" ("transition " ++ gate ++ a ++ extend ++ commit ++
    "begin_fn(prog, ir, abi, plan, out) }, _ -> fail_e(out) }")
  check wasm "lower_wasm_function" "let fidx_rel: u32 = wprog.func_count;
    transition {
      !wprog.ok || fidx_rel >= 64 || !ir.ok || ir.block_count == 0 -> {
        wprog.ok = false; wprog.err_code = |tp|::NATIVE_ERR_WASM_CAPACITY; false
      },
      !|evidence|::target_rows(ir) -> {
        wprog.ok = false; wprog.err_code = |tp|::NATIVE_ERR_UNCHECKED; false
      },
      _ -> do_lower(src, prog, ir, is_main, wprog, ws, body_bytes, fidx_rel)
    }"
  IO.println "Reviewed six target guards and 21 synchronization-related Psi tags"
