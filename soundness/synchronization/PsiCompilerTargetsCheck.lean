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
  -- These are the only library imports in the v6 source grammar.
  -- Resolution of the compiler intrinsic is still a trust boundary.
  let library := System.FilePath.mk dir / "source/library/core/concurrency"
  for (file, expected) in [
    ("atomic.omg", "use concurrency/fence_ordering.omg;
      public machine fence(ordering: |fence_ordering|::FenceOrdering);"),
    ("fence_ordering.omg", "public data FenceOrdering [copy] {
      case Receive; case Publish; case ReceivePublish; }")] do
    let some actual := tokenize (← IO.FS.readFile (library / file))
      | throw (IO.userError s!"lex {file}")
    matchTokens file actual expected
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
  let [report] := proof.imports.filter (fun ts => ["as", "sync_report", ";"].isSuffixOf ts)
    | throw (IO.userError "Changed target guard classifier binding")
  matchTokens "sync_report" report "use sync-executable/report.omg as sync_report;"
  check proof "target_rows" "ordinary(ir, ir.inst_count)
    machine ordinary(ir: @|psi|::TerminalMachine, i: u64) -> bool terminates by i {
      transition {
        i == 0 -> true,
        i >= |psi|::MAX_INSTS -> false,
        ir.insts[i].op >= |psi|::OP_LOCK_ACQUIRE && ir.insts[i].op <= |psi|::OP_LOCK_TRY -> false,
        !|sync_report|::executable_tag(|sync_report|::source_effect(ir.insts[i].op, ir.insts[i].imm)) -> false,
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
  -- All six hosted target IDs route directly to a checked ready-plan
  -- emitter. Reintroducing the removed x64 planner requires review.
  unless (x64.declarations.lookup "emit_x64_append_plan").isNone do
    throw (IO.userError "Unreviewed x64 planning entry")
  let driver ← targetFile (root / "psi-to-native/driver/driver.omg")
  for (alias, file) in [("x64", "emit"), ("arm64", "emit_arm64")] do
    let [binding] := driver.imports.filter (fun ts => ["as", alias, ";"].isSuffixOf ts)
      | throw (IO.userError "Changed emitter alias")
    matchTokens alias binding
      s!"use pipeline/03_emit/05_machine-program-to-verified-image/{file}.omg as {alias};"
  check driver "emit_body_with_ready_plan" "transition target {
    1 -> |x64|::emit_x64_with_ready_plan(prog, ir, cs, |x64|::ABI_SYSV64, plan, out),
    2 -> |arm64|::emit_arm64_with_ready_plan(prog, ir, cs, |arm64|::ABI_AAPCS64, plan, out),
    3 -> |arm64|::emit_arm64_with_ready_plan(prog, ir, cs, |arm64|::ABI_MACOS_ARM64, plan, out),
    4 -> |x64|::emit_x64_with_ready_plan(prog, ir, cs, |x64|::ABI_WIN64, plan, out),
    5 -> |arm64|::emit_arm64_with_ready_plan(prog, ir, cs, |arm64|::ABI_WIN_ARM64, plan, out),
    6 -> |x64|::emit_x64_with_ready_plan(prog, ir, cs, |x64|::ABI_MACOS_X64, plan, out),
    _ -> false
  }" true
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
  IO.println "Reviewed both v6 imports, six target guards and 21 synchronization-related Psi tags"
