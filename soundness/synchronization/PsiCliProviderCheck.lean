import PsiCliProvider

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

def main (args : List String) : IO Unit := do
  let [build,image] := args | throw (IO.userError "Expected build.omg and a published image")
  let path ← IO.FS.realPath build
  let some root := path.parent | throw (IO.userError "Missing project directory")
  let src ← IO.FS.readBinFile path
  let some k := [CliWire.Kind.arguments,.stderr].find? (fun k => src == k.build) |
    throw (IO.userError "Unreviewed Build")
  changes k ⟨root.toString,src⟩ (← IO.FS.readBinFile image)
