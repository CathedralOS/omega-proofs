import PsiGuardSource

open Omega.Synchronization.Psi.GuardSource

private def load (root : System.FilePath) : IO Sources := do
  let dir := root / "source" / "subsystems" / "interpreter"
  return {
    codec := ← IO.FS.readFile (dir / "psi_wire_codec.omg")
    syncWire := ← IO.FS.readFile (dir / "psi_wire_sync.omg")
    progress := ← IO.FS.readFile (dir / "psi_wire_progress.omg")
    startup := ← IO.FS.readFile (dir / "instructions" / "execution" / "startup.omg")
    execution := ← IO.FS.readFile (dir / "instructions" / "execution" / "execution.omg")
  }

private def tests (s : Sources) : IO Unit := do
  let cases : List (String × Sources) := [
    ("constant alias", { s with codec := s.codec.replace "P_OP_SIGNAL_WAIT: u8 = 191;" "P_OP_SIGNAL_WAIT: u8 = 190;" }),
    ("table size", { s with codec := s.codec.replace "op_tag: [u8; 4096]" "op_tag: [u8; 4095]" }),
    ("retired tag", { s with codec := s.codec.replace "192 -> true," "192 -> true, 51 -> true," }),
    ("declaration duplicated", { s with syncWire := s.syncWire ++ "\npublic const VOCABULARY: u16 = 143;" }),
    ("bad marker", { s with syncWire := s.syncWire.replace "VOCABULARY: u16 = 144;" "VOCABULARY: u16 = 143;" }),
    ("new public route", { s with execution := s.execution ++ "\npublic machine fast(m: @|pw_cod|::PsiModule) -> bool { true }" }),
    ("unbalanced block", { s with execution := s.execution ++ "}" }),
    ("wrong slot", { s with syncWire := s.syncWire.replace "m.op_tag[i]" "m.op_tag[i - 1]" }),
    ("suffix omitted", { s with syncWire := s.syncWire.replace "scan(m, m.op_count)" "scan(m, m.op_count - 1)" }),
    ("span gap", { s with progress := s.progress.replace "live - first" "live - first + 1" }),
    ("wire import", { s with progress := s.progress.replace "psi_wire_sync.omg" "replacement.omg" }),
    ("omitted clause", { s with progress := s.progress.replace "&& live_layout(module)" "" }),
    ("missing review", { s with progress := s.progress.replace "&& reviewed(module)" "" }),
    ("changed input", { s with progress := s.progress.replace "module.op_imm[slot]" "0" }),
    ("skipped ending", { s with progress := s.progress.replace "endings(module, module.blk_count)" "true" }),
    ("rebound review", { s with progress := s.progress.replace "report.omg as sync_report" "fake.omg as sync_report" }),
    ("guard disjunction", { s with progress := s.progress.replace "module.ok &&" "module.ok ||" }),
    ("unsupported syntax", { s with progress := s.progress ++ "\nconst x: u8 = \"invalid\";" }),
    ("startup", { s with startup := s.startup.replace "!|progress|::observations_bounded(program, state)" "false" }),
    ("call swap", { s with codec := (s.codec.replace "P_OP_CALL: u8 = 33;" "P_OP_CALL: u8 = 34;").replace "P_OP_CALL_UNIT: u8 = 34;" "P_OP_CALL_UNIT: u8 = 33;" }),
    ("unchecked call", { s with execution := s.execution.replace "(is_call || tag == |pw_cod|::P_OP_IO_CALL) && |sync_report|::saved_tag" "false && |sync_report|::saved_tag" }),
    ("redirect local", { s with execution := s.execution.replace "is_call && is_service" "is_service" }),
    ("resume", { s with execution := s.execution.replace "accepted && |progress|::observations_bounded(m, st)" "accepted" }),
    ("stale block", { s with execution := s.execution.replace "bslot <= m.blk_count" "true" }),
    ("resume bypass", { s with execution := s.execution.replace "observations_bounded(m, st)" "ordinary_execution(m)" }),
    ("unchecked caller", { s with progress := s.progress.replace "frames(graph, state, depth - 1)" "true" }),
    ("unreachable frame", { s with progress := s.progress.replace "graph.owner[block] as u64 != owner" "false" }),
    ("observation selector", { s with progress := s.progress.replace ">> 8) & 15) != 2" ">> 8) & 15) != 1" }),
    ("stale PC", { s with execution := s.execution.replace "pc < ocnt &&" "pc <= ocnt &&" }),
    ("address addition", { s with execution := s.execution.replace "mode, f, fop + pc)" "mode, f, fop + pc + 1)" })
  ]
  for (label, changed) in cases do
    if (check changed).isSome then
      throw <| IO.userError s!"Unrejected mutation or obsolete test pattern ({label})"
  -- A token-preserving edit and a redundant conjunct are both accepted.
  let changed := { s with progress := s.progress.replace "module.ok &&" "module.ok  && // ordinary entry\nmodule.ok &&" }
  let some p := check changed | throw <| IO.userError "Equivalent guard was refused"
  unless p.checks.length == 5 do throw <| IO.userError "Expected the actual five clauses"
  IO.println s!"Passed {cases.length} negative controls and equivalent-source control"

private def run (root : String) (test : Bool) : IO UInt32 := do
  let src ← load root
  let some p := check src | do
    IO.eprintln "Rejected guard source. Check signatures, constants, scopes and guard grammar."
    return 1
  if test then tests src
  IO.println s!"Checked five raw guard sources ({p.tags.length} operation tags, {p.checks.length} clauses)"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [root] => run root false
  | ["--test", root] => run root true
  | _ =>
    IO.eprintln "Usage: lean --run PsiGuardCheck.lean [--test] OMEGA_ROOT"
    return 2
