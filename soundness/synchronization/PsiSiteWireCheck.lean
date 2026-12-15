import PsiSiteWire

open Omega.Synchronization.Compiler ExitWire

-- Locate the two kinds in the first dormant caller by consuming complete
-- records. These positions are only used for negative tests. Never give
-- the verifier an offset or an alternative bound.
private def locate : Read (ExitWire.Cursor × Nat × Nat × Nat) := do
  discard (SiteWire.machineSection none)
  discard (SiteWire.machine 1)
  let start ← get
  discard (SiteWire.machineHeader 2)
  let (block,ops) ← SiteWire.blockHeader
  need (block == 1 && ops == 2) "expected the two-operation caller"
  discard SiteWire.operationHeader
  let localKind := (← get).pos
  need (decide ((← SiteWire.operationKind) = .localOp)) "expected a local operation"
  tag 0
  discard SiteWire.operationHeader
  let callKind := (← get).pos
  need (decide ((← SiteWire.operationKind) = .call 3)) "expected direct call to 3"
  let crossing := (← get).pos
  tag 0
  return (start,localKind,callKind,crossing)

-- Test the independent reader before publication integrity checks could
-- mask the result. None of these changed snapshots is eligible to run.
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected the issued publication")
  let b ← IO.FS.readBinFile file
  let some code := SiteWire.decode? none b | throw (IO.userError "Expected valid machine bodies")
  let .ok ((start,localKind,callKind,crossing),_) := locate.run ⟨b,0,b.size,0⟩ |
    throw (IO.userError "Review the dormant-call fixture")
  unless b[callKind + 1]? == some 3 do throw (IO.userError "Unexpected direct call")
  let malformed : List (Nat × UInt8) := [
    (callKind+1,4), (callKind+1,0), (callKind+8,1), (crossing,1),
    (callKind,139), (callKind,255), (localKind,119), (localKind,127),
    (localKind,128), (localKind,134), (localKind,146)]
  for (pos,value) in malformed do
    let changed := b.set! pos value
    unless b != changed && (SiteWire.decode? none changed).isNone do
      throw (IO.userError s!"Unexpected acceptance at {pos} with byte {value}")
  -- Keep the whole image available beyond the declared semantic limit.
  let .ok (_,stop) := (SiteWire.machine 2).run start | throw (IO.userError "Missing second machine")
  for pos in [start.pos:stop.pos] do
    if ((SiteWire.machine 2).run { start with limit := pos }).isOk then
      throw (IO.userError s!"Machine crossed section limit at {pos}")
  unless SiteWire.check none b code do throw (IO.userError "Original failed recheck")
  IO.println s!"Refused {malformed.length} body mutations and {stop.pos - start.pos} shorter section limits."
