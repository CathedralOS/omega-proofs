import PsiCliProvider
import PsiStorageProvider

open Omega.Synchronization.Compiler

-- Test the byte reader directly. A stale manifest or a disagreement
-- between copies would otherwise hide a provider comparison failure.
private def changes (k : CliWire.Kind) (build : ServiceBuild.Project) (pub : ByteArray) :
    IO Unit := do
  let some r := CliWire.decode? k pub | throw (IO.userError "Unsupported CLI service image")
  unless CliWire.check k build pub r.code do throw (IO.userError "Mismatched Build or image")
  let .ok (header,last) := (CliWire.read k).run ⟨pub,0,pub.size,0⟩ |
    throw (IO.userError "Missing provider section")
  unless header.providers = k.expected do throw (IO.userError "Unreviewed provider roster")
  -- Locate the selected public method, not the final dormant machine.
  -- A parameter adds an index, type, multiplicity, access and two
  -- empty tables. Every row has a present owner and a singleton ceiling.
  let sizes := header.providers.candidates.map fun c =>
    109 + 22 * c.parameters.length + 8 * c.refinement.length
  let index := if k == .arguments then 1 else 0
  let start := last.pos - (sizes.drop index).sum
  let owner := start + 8 + 4*4 + 4 + 4*4 + 1
  let machine := owner + 32
  let slot := machine+8+4
  let swap : UInt8 := if k == .arguments then 2 else 3
  let flip := fun n => (n, pub[n]! ^^^ 1)
  let edits : List (String × (Nat × UInt8)) := [
    ("requirement",flip (start+8)), ("source requirement",flip (start+12)),
    ("receiving",flip (start+20)), ("provider",(start+28,pub[start+28]! - 1)),
    ("declaration",flip (start+32)), ("callable",flip (start+36)),
    ("source callable",flip (start+40)), ("owner",flip owner),
    ("other machine",(machine,swap)), ("type",flip (slot+4)),
    ("access",(slot+13,if k == .arguments then 2 else 3)),
    ("refinement",flip (slot+26)), ("ceiling",(start+139-8,2))]
  for (field,offset,value) in edits do
    let other := pub.set! offset value
    -- Keep syntax, dispatch class and all machine bodies readable.
    let some new := CliWire.decode? k other | throw (IO.userError s!"Malformed {field} test")
    unless new.code = r.code ∧ new.graph = r.graph ∧ new.providers ≠ r.providers do
      throw (IO.userError s!"Expected provider-only change to {field}")
    if CliWire.check k build other r.code then throw (IO.userError s!"Accepted changed {field}")
  let relocated := { build with directory := build.directory ++ "/another" }
  let renamed := { build with source := build.source.push 10 }
  let some m := r.code.head? | throw (IO.userError "No entry")
  let redirected := { m with entry := m.entry+1 } :: r.code.tail
  if CliWire.check k relocated pub r.code || CliWire.check k renamed pub r.code ||
      CliWire.check k build pub redirected || CliWire.check k build pub r.code.dropLast then
    throw (IO.userError "Accepted a project, control or machine roster change")
  IO.println s!"{k.service} refused {edits.length} provider-only edits and 4 project or code changes."

-- Offsets below are test inputs relative to the independently parsed
-- declaration prefix. No offset from a caller enters the production reader.
private def storageChanges (k : StorageWire.Kind) (build : ServiceBuild.Project)
    (pub : ByteArray) : IO Unit := do
  let .ok (r,_) := (StorageWire.image k).run ⟨pub,0,pub.size,0⟩ |
    throw (IO.userError "Unsupported storage image")
  unless StorageWire.Fits k build r.code r do throw (IO.userError "Wrong storage project")
  let .ok (_,c) := (ExitWire.storageEnvelope (k == .buffer) 454).run ⟨pub,0,pub.size,0⟩ |
    throw (IO.userError "Missing declarations")
  let (types,boundaries,abi,selections,behavior) := match k with
    | .metadata => (25523,41028,228532,315,27598)
    | .buffer => (50243,6255,54806,1226,6704)
  let first := c.pos + types
  let selected := first + boundaries + abi
  let provider := selected + selections + behavior + 8
  let flip := fun n => (n,pub[n]! ^^^ 1)
  let common := [("structural catalog",flip c.pos),("ABI",flip (first+boundaries+13)),
    ("selection owner",flip (selected+39)),("candidate owner",flip (provider+45)),
    ("candidate machine",flip (provider+77))]
  let edits := common ++ (match k with
    | .metadata => [("newfstatat schema",flip (first+40461+9))]
    | .buffer => [
      ("initialization as provider",(first+1939+162,0)),
      ("plain retirement",(first+2629+163,2)),
      ("shared view as mutable",(first+3240+168,1)),
      ("mutable view as shared",(first+3668+168,0))])
  for (field,offset,value) in edits do
    unless offset < pub.size && pub[offset]! != value do
      throw (IO.userError s!"Invalid test for {field}")
    if (StorageWire.decode? k (pub.set! offset value)).isSome then
      throw (IO.userError s!"Accepted changed {field}")
  let some entry := r.code.head? | throw (IO.userError "No entry")
  let redirected := { entry with entry := entry.entry+1 } :: r.code.tail
  if decide (StorageWire.Fits k { build with directory := build.directory ++ "/other" } r.code r) ||
      decide (StorageWire.Fits k { build with source := build.source.push 10 } r.code r) ||
      decide (StorageWire.Fits k build redirected r) || decide (StorageWire.Fits k build r.code.tail r) then
    throw (IO.userError "Accepted changed storage project or control")
  IO.println s!"{k.product} refused {edits.length} catalog edits and 4 project or code changes."

def main (args : List String) : IO Unit := do
  let [build,image] := args | throw (IO.userError "Expected build.omg and a published image")
  let path ← IO.FS.realPath build
  let some root := path.parent | throw (IO.userError "Missing project directory")
  let src ← IO.FS.readBinFile path
  if let some k := [StorageWire.Kind.metadata,.buffer].find? (fun t => src == t.build) then
    return ← storageChanges k ⟨root.toString,src⟩ (← IO.FS.readBinFile image)
  let some k := [CliWire.Kind.arguments,.stderr].find? (fun k => src == k.build) |
    throw (IO.userError "Unreviewed Build")
  changes k ⟨root.toString,src⟩ (← IO.FS.readBinFile image)
