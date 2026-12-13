import PsiGuardInventory

open Omega.Synchronization.Psi.GuardInventory

-- Enumerate the entire interpreter tree. Do not follow links or silently
-- accept a partial walk. The depth limit bounds recursion and rejects overflow.
private def readTree (root : System.FilePath) (base : String) : Nat → IO (List Source)
  | 0 => throw (IO.userError "Interpreter directory depth limit exceeded")
  | remaining+1 => do
    let mut files := []
    for entry in ← root.readDir do
      let path := base ++ entry.fileName
      match (← entry.path.symlinkMetadata).type with
      | .dir =>
        files := (← readTree entry.path (path ++ "/") remaining) ++ files
      | .file =>
        if entry.fileName.endsWith ".omg" then
          files := (path, ← IO.FS.readFile entry.path) :: files
      | _ => throw (IO.userError s!"Unexpected link or device {entry.path}")
    return files

private def rejected (condition : Bool) (reason : String) : IO Unit := do
  if !condition then throw (IO.userError s!"Inventory control failed ({reason})")

private def test (files : List Source) (r : Report) : IO Unit := do
  -- Attach synthetic files to the checked inventory without re-reading or
  -- rewriting the tree. An added public row must change the multiset.
  let publicRows := [
    "public machine extra(m: @|wire|::PsiModule) -> bool { true }",
    "public /* note */ machine fresh() -> PsiModule { crash Trap; }",
    "public\nmachine generic<const T: u8>(m: @mutable PsiModule) { }"]
  for text in publicRows do
    let some add := inspect ("extra.omg", text) | throw (IO.userError "Expected a parsed extra API")
    rejected (!decide (Closed (merge [r, add]))) "additional public API"
  for text in [
      "machine extra() { eval_simple_inner(m, st, f, oidx) }",
      "machine extra() { |pw_exe|::eval_simple_inner /**/ (m, st, f, oidx) }",
      "machine extra() { let indirect = run_host_steps; }",
      "machine extra() { run_host_steps(m, slot, count, fuel, st, mem, env) }",
      "public machine run_host_steps(m: @PsiModule) {}",
      "/* unfinished comment before PsiModule",
      "machine extra() { \"PsiModule",
      "machine extra() { } public machine leak(m: @PsiModule) {"] do
    rejected (inspect ("extra.omg", text)).isNone "unclassified reference or malformed source"
  let inert := "// public machine decoy(m: @PsiModule) {}\n" ++
    "machine inert() { \"\\\"eval_simple_inner(m, st, f, oidx)\" /* run_host_steps() */ }"
  let some blank := inspect ("inert.omg", inert) | throw (IO.userError "Comment control failed")
  unless decide (Closed (merge [r, blank])) do throw (IO.userError "Literal counted as a call")
  rejected (!decide (Closed {r with calls := r.calls.drop 1})) "missing use"
  rejected (!decide (Closed {r with helpers := leaf :: r.helpers})) "duplicate private definition"
  rejected (!decide (Closed {r with exports := r.exports.drop 1})) "missing export"
  rejected (!decide (Closed {r with calls := (hostLoop, hostLoop) :: r.calls})) "extra recursion"
  let some source := files.lookup loopFile | throw (IO.userError "No execution module")
  for (old, replacement) in [
      ("use psi_wire_exec.omg as pw_exe;", "use unrelated.omg as pw_exe;"),
      ("eval_simple_inner(m, st, f, oidx)", "eval_simple_inner(m, st, f, oidx + 1)"),
      ("|pw_exe|::eval_simple_inner", "|other|::eval_simple_inner")] do
    rejected (inspect (loopFile, source.replace old replacement)).isNone old
  IO.println "Passed 18 inventory rejection controls and the comment and literal control"

private def run (root : String) (controls : Bool) : IO UInt32 := do
  let files ← readTree (System.FilePath.mk root / "source" / "subsystems" / "interpreter") "" 64
  let some report := accept files | do
    for f in files do
      if (inspect f).isNone then IO.eprintln s!"Unsupported declaration or call in {f.1}"
    IO.eprintln "Interpreter inventory rejected"
    return 1
  if controls then test files report
  IO.println s!"Checked {files.length} Omega files, {report.exports.length} public APIs ({dispatch.length} dispatch), {report.calls.length} private calls"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [root] => run root false
  | ["--test", root] => run root true
  | _ =>
    IO.eprintln "Usage: lean --run PsiGuardInventoryCheck.lean [--test] OMEGA_ROOT"
    return 2
