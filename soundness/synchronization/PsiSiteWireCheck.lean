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
  for op in [4,5,6,7,8,9,25,26,27] do
    let b := ByteArray.mk (inputs ++ #[op,2,8,0,0,0,0,0,1,0,0,0])
    let .ok (_,stop) := SiteWire.siteScalarTerm.run ⟨b,0,b.size,0⟩ |
      throw (IO.userError s!"Expected binary scalar term {op}")
    unless stop.pos == b.size do throw (IO.userError "Misaligned scalar term")
    for bad in [b.set! inputs.size 255, b.set! (inputs.size+2) 0,
                b.set! (inputs.size+4) 1, b.set! (inputs.size+8) 0] do
      if (SiteWire.siteScalarTerm.run ⟨bad,0,bad.size,0⟩).isOk then
        throw (IO.userError s!"Malformed binary scalar term {op}")

  -- A guarded crash contains a proposition and a frontier, no PC.
  let crash := ByteArray.mk #[4,1,0,0,0,0,0,0,0,1,1,0,0,0,1,0,0,0,1,0,0,0,0]
  let .ok ((0,.abort),stop) := SiteWire.terminator.run ⟨crash,0,crash.size,0⟩ |
    throw (IO.userError "Expected guarded crash")
  unless stop.pos == crash.size do throw (IO.userError "Misaligned guarded crash")
  for bad in [crash.set! 10 0, crash.set! 14 0, crash.set! 18 255, crash.extract 0 22] do
    if (SiteWire.terminator.run ⟨bad,0,bad.size,0⟩).isOk then
      throw (IO.userError "Accepted malformed crash guard")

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

-- Substitutions use relative offsets in these test images only. Locate
-- both tables by consuming the preceding fields from byte zero. Never
-- pass a position or a replacement roster into the admission decision.
private def providerCases (file : String) : IO Unit := do
  let b ← IO.FS.readBinFile file
  let kind := some ServiceWire.Profile.console
  let start : ExitWire.Cursor := ⟨b,0,b.size,0⟩
  let .ok (_,selections) := (SiteWire.prefixTables kind).run start |
    throw (IO.userError "Expected fused console selections")
  let .ok ((actual,_),after) := (SiteWire.providerSection kind).run start |
    throw (IO.userError "Expected a complete candidate roster")
  unless actual = ServiceWire.expectedProviders .console [] do
    throw (IO.userError "Unexpected console provider roster")
  let some declarations := ServiceWire.decode? .console b |
    throw (IO.userError "Missing service declarations")
  let .ok _ := (SiteWire.machineSection kind).run start |
    throw (IO.userError "Original provider table failed recheck")
  -- Two empty counts follow the last selection. Its package and custody
  -- keys are separated by the custody kind and package-present byte.
  let custody := selections.pos - 8 - 32
  let owner := custody - 2 - 32
  let target := owner - 2 - 4 * 4 - 1 - "linux_x86_64".utf8ByteSize
  -- Each row has two IDs, eight identity indices, five counts, a
  -- present key and a singleton ceiling. A slice adds one parameter
  -- and a positional refinement. Change the last plain and slice rows.
  let fixed := 2 * 8 + 8 * 4 + 5 * 4 + 33 + 8
  let exitRow := after.pos - fixed
  let sliceRow := exitRow - fixed - 22 - 8
  let source := exitRow + 8 + 4 * 4 + 4 + 4 * 4 + 1
  let machine := source + 32
  let parameter := sliceRow + (machine - exitRow) + 8 + 4
  let flip := fun (pos : Nat) => (pos,b[pos]! ^^^ 1)
  let swapped := [flip owner,flip custody]
  let edits : List (String × List (Nat × UInt8)) := [
    ("target", [flip target]), ("schema", [flip (owner-18)]),
    ("provider", [flip (owner-6)]), ("same wrong owner and custody", swapped),
    ("source package", [flip source]), ("coordinated keys", flip source :: swapped),
    ("duplicate slot", [(exitRow,7)]), ("candidate", [(machine,8)]),
    ("target high byte", [flip (machine+7)]), ("requirement", [flip (exitRow+8)]),
    ("source requirement", [flip (exitRow+12)]), ("application", [flip (exitRow+16)]),
    ("receiver", [flip (exitRow+20)]), ("provider identity", [flip (exitRow+28)]),
    ("provider declaration", [flip (exitRow+32)]), ("method", [flip (exitRow+36)]),
    ("source method", [flip (exitRow+40)]), ("signature index", [flip parameter]),
    ("signature type", [flip (parameter+4)]), ("multiplicity", [(parameter+12,2)]),
    ("access", [(parameter+13,3)]), ("refinement", [flip (parameter+26)]),
    ("service ceiling", [(after.pos-8,2)])]
  for (field,changes) in edits do
    let image := changes.foldl (fun data (pos,value) => data.set! pos value) b
    -- A malformed frame or a changed proof scope would mask this issue.
    unless ServiceWire.decode? .console image = some declarations do
      throw (IO.userError s!"Changed declarations while testing {field}")
    let .error reason := (SiteWire.machineSection kind).run ⟨image,0,image.size,0⟩ |
      throw (IO.userError s!"Accepted changed {field}")
    unless reason.startsWith "unexpected provider selections or candidates at " do
      throw (IO.userError s!"Unexpected error for {field}: {reason}")
  IO.println s!"exit candidate offset={machine}"
  IO.println s!"Bound {actual.selections.length} selections and {actual.candidates.length} candidates. Refused {edits.length} provider changes."

-- Test the independent reader before publication integrity checks could
-- mask the result. None of these changed snapshots is eligible to run.
def main (args : List String) : IO Unit := do
  if let ["--providers",file] := args then return ← providerCases file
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
