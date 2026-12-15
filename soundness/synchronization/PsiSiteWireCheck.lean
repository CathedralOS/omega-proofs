import PsiSiteWire

open Omega.Synchronization.Compiler ExitWire

-- Diagnose the first unsupported field in each retained publication
-- before paying for a rebuild. A caller-chosen profile and a partial
-- read cannot grant a launch or a control receipt.
private def probe (profile : String) (files : List String) : IO Unit := do
  let kind : CallGraph.Profile ← match profile with
    | "plain" => pure none
    | "exit" => pure (some .exit)
    | "output" => pure (some .output)
    | "console" => pure (some .console)
    | _ => throw (IO.userError "Expected plain, exit, output or console")
  if files.isEmpty then throw (IO.userError "Expected at least one publication")
  let mut failed := 0
  for file in files do
    try
      let b ← IO.FS.readBinFile file
      match (SiteWire.read kind).run ⟨b,0,b.size,0⟩ with
      | .error msg => throw (IO.userError msg)
      | .ok (ms,stop) =>
        let n := (ms.map fun m => (m.blocks.map (·.sites.length)).sum).sum
        IO.println s!"{file} read {ms.length} machines and {n} sites through offset {stop.pos}"
    catch e =>
      failed := failed + 1
      IO.eprintln s!"{file} refused ({e})"
  if failed > 0 then throw (IO.userError s!"Refused {failed} of {files.length} publications")

-- A scalar invariant precedes the machine table in LED Mixer. Its
-- operator must consume exactly the two roots in postorder, including
-- when wrapping and saturating operators have the same operand types.
private def scalarRows : IO Unit := do
  let input := fun (i : UInt8) => #[1,i,0,0,0,0,0,0,0,2,2,8,0]
  let inputs : Array UInt8 := #[3,0,0,0] ++ input 1 ++ input 2
  for op in [4,5,6,7,8,9] do
    let b := ByteArray.mk (inputs ++ #[op,2,8,0,0,0,0,0,1,0,0,0])
    let .ok (_,stop) := SiteWire.siteScalarTerm.run ⟨b,0,b.size,0⟩ |
      throw (IO.userError s!"Expected binary scalar term {op}")
    unless stop.pos == b.size do throw (IO.userError "Misaligned scalar term")
    for bad in [b.set! inputs.size 255, b.set! (inputs.size+2) 0,
                b.set! (inputs.size+4) 1, b.set! (inputs.size+8) 0] do
      if (SiteWire.siteScalarTerm.run ⟨bad,0,bad.size,0⟩).isOk then
        throw (IO.userError s!"Malformed binary scalar term {op}")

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
  if let "--probe" :: profile :: files := args then return ← probe profile files
  let [file] := args | throw (IO.userError "Expected the issued publication")
  scalarRows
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
