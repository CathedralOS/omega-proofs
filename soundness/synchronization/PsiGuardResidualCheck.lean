import PsiGuardResidual

open Omega.Synchronization.Psi GuardResidual GuardInventory

-- Mutations operate on the real tokenized declarations after parsing.
-- Each positive check must fail when its guard or callee is changed.
private def mutate (p : Parsed) (file name : String) (targets : List String)
    (guardFn : GuardSource.Scope → Option Unit) : IO Unit := do
  let some s := p.lookup file | throw (IO.userError s!"Missing {file}")
  let some body := s.declarations.lookup name | throw (IO.userError s!"Missing {name}")
  let some victim := targets.find? (body.contains ·)
    | throw (IO.userError s!"Missing mutation in {name}")
  let changed := body.map fun t => if t == victim then "bypass" else t
  let malformed := { s with declarations := s.declarations.map fun (n, row) =>
    (n, if n == name then changed else row) }
  unless (guardFn malformed).isNone do
    throw (IO.userError s!"Uncaught mutation in {file} {name} {victim}")

private def test (p : Parsed) : IO Unit := do
  for r in routes do
    let targets := ["ordinary_execution", "pending_provider_request", "start_with_program",
      "resume_until", "resume", "run_psi_module", "complete_native_provider_result",
      "read_native_provider_argument", "psi_run_module_with_host", "pw_evl", "chk_step"]
    mutate p r.file r.name targets (checkRoute · r)
    if r.name == "eval_simple_op" then
      mutate p r.file r.name ["saved_tag"] (checkRoute · r)
      mutate p r.file r.name ["op_imm"] (checkRoute · r)
  let controls := [
    (host, "pending_provider_request", "ordinary_execution", pendingGuard),
    (host, "pending_provider_request", "pending_native_provider_step", pendingGuard),
    (host, "pending_provider_request", "blk_count", pendingGuard),
    (host, "CHK_HOST_DENIED", "216", pendingGuard),
    (exec, "eval_simple_inner", "is_sync_op", innerGuard),
    (wire, "decode_psi_module", "PSI_ERR_TRAILING", headerGuard),
    (wire, "decode_psi_module_core", "84", headerGuard),
    (wire, "decode_psi_module_core", "vocabulary", headerGuard),
    (wire, "decode_psi_module_core", "supported", headerGuard),
    (codec, "PSI_FORMAT_MARKER", "321", codecGuard),
    (codec, "valid_sync_payload", "15", codecGuard),
    (codec, "r_u16", "131070", codecGuard),
    (codec, "r_u16", "8", codecGuard),
    (evalFile, "decode_op_row", "P_OP_FSQRT", tagGuard),
    (evalFile, "decode_op_row", "canonical", tagGuard),
    (evalFile, "decode_op_row", "sync_header", tagGuard),
    (evalFile, "decode_op_row", "valid_sync_payload", tagGuard),
    (evalFile, "encode_op_row", "WIRE_FSQRT", tagGuard)]
  for (file, name, token, guardFn) in controls do mutate p file name [token] guardFn
  for bad in ["guard { } { } reject", "guard { } , _ -> true, { } reject", "guard true reject"] do
    let some ts := tokenize bad | throw (IO.userError "Bad test template")
    if (matchesBody ts (.block "guard" "reject")).isSome then
      throw (IO.userError "Unbounded branch hole")
  IO.println s!"Rejected {routes.length + controls.length + 2} declaration mutations and 3 branch mutations"

private def run (root : String) (controls : Bool) : IO UInt32 := do
  let dir := System.FilePath.mk root / "source" / "subsystems" / "interpreter"
  let mut sources := []
  for name in [wire, host, exec, evalFile, codec] do
    sources := (name, ← IO.FS.readFile (dir / name)) :: sources
  let some p := parse sources | do
    IO.eprintln "Malformed or missing interpreter declaration"
    return 1
  unless project p do
    for r in routes do
      if !checked p r then IO.eprintln s!"Rejected {r.file} {r.name}"
    for (name, f) in [(host, pendingGuard), (exec, innerGuard), (codec, codecGuard),
                     (wire, headerGuard), (evalFile, tagGuard)] do
      if ((p.lookup name).bind f).isNone then IO.eprintln s!"Rejected guard in {name}"
    return 1
  if controls then test p
  IO.println s!"Checked {routes.length} dispatch wrappers and provider, evaluator and decoder guards"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [root] => run root false
  | ["--test", root] => run root true
  | _ =>
    IO.eprintln "Usage: lean --run PsiGuardResidualCheck.lean [--test] OMEGA_ROOT"
    return 2
