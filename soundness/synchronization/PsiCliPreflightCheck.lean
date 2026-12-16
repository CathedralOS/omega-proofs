import PsiCliProduction
import PsiCliDescriptors

namespace Omega.Synchronization.Compiler.CliPreflight

-- Inject shortcuts in the parsed graph, below the input digest. Each
-- earlier error successor must be unable to reach the guest action.
def rustFlow (root : System.FilePath) : IO Unit := do
  let src ← CliInstallation.readFiles root (root / "source/library") CliMir.files
  let raw ← IO.FS.readBinFile CliMir.compiled.1
  let some b := CliMir.review raw src | throw (IO.userError "Unreviewed Rust CLI control flow")
  let mut refused := 0
  let g := b.graph
  for pc in CliMir.entries do
    for e in [CliMir.supply,CliMir.binding,CliMir.serial] do
      let bad := {g with edges := (e.1,e.2+1)::(e.2+1,17000)::g.edges, entry := pc}
      if CliFlow.separates bad (CliFlow.cut bad [e]) then
        throw (IO.userError s!"Accepted a shortcut around {e} from {pc}")
      refused := refused+1
  for a in CliMir.production do
    let scope := a.scope g
    let bad := {scope with edges := (a.pass.1,30000)::(30000,a.result)::g.edges}
    if CliFlow.separates bad (CliFlow.cut bad [a.pass]) then
      throw (IO.userError s!"Accepted unchecked runtime product at {a.pass}")
    refused := refused+1
  let ctor := CliMir.constructorGraph g
  for e in CliMir.checks do
    let bad := {ctor with edges := (e.1,16036)::ctor.edges}
    if CliFlow.separates bad (CliFlow.cut bad [e]) then
      throw (IO.userError s!"Accepted unchecked serial owner at {e}")
    refused := refused+1
  let broken := {g with edges := g.edges.filter (·.2 != 17000)}
  if (CliMir.route broken 0).isSome || (CliMir.review (raw.push 0) src).isSome then
    throw (IO.userError "Accepted disconnected or changed Rust control flow")
  for (_,i) in src.zipIdx do
    let (path,bytes) := src[i]!
    if (CliMir.review raw (src.set i (path,bytes.push 0))).isSome ||
        (CliMir.review raw (src.eraseIdx i)).isSome then
      throw (IO.userError s!"Accepted changed Rust caller {path}")
    refused := refused+2
  IO.println s!"cli-mir functions={CliMir.directory.length} blocks={b.terms.size} edges={g.edges.length} roots={CliMir.entries.length} constructor={CliMir.checks.length} producer={CliMir.production.length} rejected={refused+2}"

-- Exercise the selection reader before any publication hash or report
-- comparison. A provider for another target may be offered at the same
-- boundary and still cannot stand in for the chosen application.
private def selectionControls (pub : ByteArray) (p : CliCode.Program)
    (t : Hosted.Link.Bindings) : IO Nat := do
  let some ss := CliSelection.read pub | throw (IO.userError "Missing provider selections")
  let cs := CliSelection.candidates ss p.candidates
  unless CliSelection.valid ss p.candidates && CliSelection.agrees cs t do
    throw (IO.userError "Unexpected Linux provider selection")
  let mut n := 0
  for (s,i) in ss.zipIdx do
    if s.target == "linux_x86_64" then
      let bad := [{s with target := "linux_arm64"}, {s with schema := s.schema ++ "x"},
        {s with application := s.application ++ "x"}, {s with declaration := s.declaration ++ "x"},
        {s with provider := s.provider ++ "x"}, {s with specialization := some s.application},
        {s with owner := s.owner ++ "x"}, {s with custodian := s.custodian ++ "x"}]
      for rows in [ss.eraseIdx i, s :: ss] ++ bad.map (ss.set i ·) do
        if CliSelection.valid rows p.candidates then
          throw (IO.userError s!"Accepted changed provider selection {i}")
        n := n + 1
  -- Mutate the typed join while retaining each boundary and machine ID.
  -- This checks the selected application even for candidates with no slot.
  for c in cs do
    let suppliers := (CliSelection.linux ss).filter (CliSelection.belongs · c)
    let [s] := suppliers | throw (IO.userError "Nonunique Linux selection")
    for other in [{c with receiving := c.receiving ++ "x"},
                  {c with application := c.application ++ "x"},
                  {c with owner := none}] do
      if (CliSelection.linux ss).any (CliSelection.belongs · other) then
        throw (IO.userError s!"Accepted a different application for {s.schema}")
      n := n + 1
  for ((k,f,m),i) in t.zipIdx do
    if f == 2 || f == 3 then
      let wrong := t.set i (k,f,m+1)
      unless CliSelection.localPlan wrong == CliSelection.localPlan t &&
          !CliSelection.agrees cs wrong && !CliSelection.agrees cs (t.set i (k,253,0)) do
        throw (IO.userError s!"Changed or missing guest accepted at {k}")
      n := n + 2
  let key := Control.slotKey 1 false
  let other := t.map fun (k,f,m) => if k == key then (k,2,23) else (k,f,m)
  unless p.offers.contains (1,23) && t.lookup key == some (2,9) &&
      CliSelection.localPlan other == CliSelection.localPlan t && !CliSelection.agrees cs other do
    throw (IO.userError "Review the alternate console control")
  -- Provider count, Linux target byte, custody key and trailing table.
  for pos in [37902651,37902659,37902755,37909544] do
    let bad := pub.set! pos (pub[pos]! ^^^ 1)
    if CliSelection.check bad p.candidates t then
      throw (IO.userError s!"Accepted changed provider bytes at {pos}")
    n := n + 1
  return n+1

-- Recompute demand from the empty installation. In particular a
-- method can be selected even if only a sibling is called.
def services (pub : ByteArray) (p : CliCode.Program) (i : CliSupplies.Installation) : IO Unit := do
  let surfaces ← IO.ofExcept (CliClosure.read pub)
  let some ss := CliSelection.read pub | throw (IO.userError "Missing Linux choices")
  let some gs := CliClosure.groups pub p | throw (IO.userError "Missing receiver service methods")
  let once := CliClosure.advance p gs []
  let twice := CliClosure.advance p gs once
  let all := (CliSelection.candidates ss p.candidates).map (fun c => (c.boundary,c.machine))
  unless once.length == 67 && twice == i.checked && i.checked.length == 117 &&
      i.checked == all.mergeSort (fun a b => a.1 ≤ b.1) &&
      (CliClosure.close (CliClosure.advance p gs) 2 []).isNone do
    throw (IO.userError "Unexpected provider reach or premature settlement")
  let active := CliClosure.reached p twice
  let inactive := (CliClosure.keys p).filter fun k =>
    (twice.lookup (k/2)).isSome && !active.contains k
  unless inactive.length == 17 do throw (IO.userError "Review inactive members of demanded services")
  let mut n := 1
  for (choice,s) in (CliSelection.linux ss).zip surfaces do
    let m :: rest := s.methods | throw (IO.userError "Empty service")
    for edit in [{s with methods := rest}, {s with methods := m::s.methods},
                 {s with methods := (m ++ "x")::rest}, {s with application := s.application ++ "x"}] do
      if (CliClosure.group choice edit p.candidates).isSome then
        throw (IO.userError "Accepted a changed service schema")
      n := n+1
  IO.println s!"cli-closure services={gs.length} first={once.length} settled={twice.length} inactive={inactive.length} rejected={n}"

-- Mutate the inputs of the Rust installation check, independently of
-- serial projection and of the older View-level negative controls.
def ordinary {src pub lock pin} (t : Ticket src pub lock pin) : IO Unit := do
  let proof ← IO.ofExcept (CliSupplies.validate t)
  let i := proof.supplies
  services pub t.program i
  let f := CliOrdinary.initial proof
  let some v := CliOrdinary.receive pub f | throw (IO.userError "No ordinary receiver")
  unless CliInvocation.receiver t v && CliInvocation.prepare v t.plan.live.contains do
    throw (IO.userError "Reconstructed installation failed before invocation")
  let fresh := CliSupplies.fresh pub t.program
  let rejects := fun j => !CliSupplies.agrees fresh j
  let mut n := 0
  for ((k,m),idx) in i.checked.zipIdx do
    unless rejects {i with checked := i.checked.set idx (k,m+1)} do
      throw (IO.userError s!"Replaced checked candidate {k}")
    n := n+1
  for id in i.descriptors do
    unless rejects {i with descriptors := i.descriptors.erase id} do
      throw (IO.userError s!"Missing descriptor {id}")
    n := n+1
  for id in i.numeric do
    unless rejects {i with numeric := i.numeric.erase id} do
      throw (IO.userError s!"Missing numeric import {id}")
    n := n+1
  for id in i.synchronous do
    unless rejects {i with synchronous := i.synchronous.erase id} do
      throw (IO.userError s!"Missing synchronous import {id}")
    n := n+1
  let other := {i with checked := (70,148) :: i.checked}
  let collision := {i with numeric := i.descriptors ++ i.numeric}
  let image := {f.installation with bytes := pub.push 0}
  unless n == 199 && rejects {i with completions := [(164,164)]} &&
      !CliSupplies.agrees none i && rejects other &&
      (CliSupplies.capture t.program collision).isNone &&
      (CliOrdinary.project pub t.program {f with installation := image}).isNone &&
      (CliOrdinary.receive pub {f with supplied := other}).isNone do
    throw (IO.userError "Accepted a missing, competing or foreign installation")
  IO.println s!"cli-ordinary checked={i.checked.length} descriptors={i.descriptors.length} synchronous={i.synchronous.length} numeric={i.numeric.length} slots={v.bindings.length} rejected={n+6}"

-- Negative controls use a synthetic view made from the preflight, never
-- either retained launch. Even coordinated edits to a report and its
-- dispatch must still match the independently derived bytes and plan.
def controls {src pub lock pin} (t : Ticket src pub lock pin)
    (inputs : CliInputs.Sources) : IO Nat := do
  let v := CliRust.expected t
  let accept := CliRust.check t inputs.selector
  unless CliInvocation.receiver t v && CliRust.admit t inputs (some v) && !CliRust.admit t inputs none &&
      CliInvocation.prepare v t.plan.live.contains do
    throw (IO.userError "Expected exactly the calculated CLI plan")
  let mut n := (← selectionControls pub t.program v.bindings) + 1
  for ((key,fact,target),i) in v.bindings.zipIdx do
    let rows := v.bindings.set i (key,fact,target+1)
    if accept {v with bindings := rows} then throw (IO.userError s!"Changed CLI binding {key}")
    n := n + 1
  for ((key,target),i) in v.offers.zipIdx do
    if accept {v with offers := v.offers.set i (key,target+1)} then
      throw (IO.userError s!"Changed CLI provider offer {i}")
    n := n + 1
  for ((id,req),i) in v.exits.zipIdx do
    let rows := v.exits.set i (id,req+1)
    if accept {v with exits := rows, requirements := rows} then
      throw (IO.userError s!"Changed CLI completion {i}")
    n := n + 1
  let a := v.installation
  let m :: rest := v.code | throw (IO.userError "Missing CLI code")
  let b :: blocks := m.blocks | throw (IO.userError "Missing CLI block")
  let moved := {m with blocks := {b with sites := .localOp :: b.sites} :: blocks}
  for other in [{v with code := moved :: rest},
                {v with installation := {a with entry := a.entry+1}},
                {v with installation := {a with bytes := a.bytes.push 0}},
                {v with installation := {a with descriptors := [1]}},
                {v with installation := {a with bodies := a.bodies.drop 1}}] do
    if accept other then throw (IO.userError "Changed CLI installation")
    n := n + 1
  if CliRust.check t (inputs.selector.push 0) v then throw (IO.userError "Changed Rust selector")
  -- Change the high byte of the real exit requirement while leaving the
  -- local declarations intact. Check the decoder, independently of hashing.
  let some d := CliDispatch.exits pub | throw (IO.userError "Missing exit declaration")
  let atByte := d.requirementPos + 7
  if CliDispatch.exits (pub.set! atByte 1) |>.isSome then
    throw (IO.userError "Changed public exit requirement")
  -- Swap the stdout/stderr constants and change each forwarding bridge's
  -- first argument. Require the raw operand check itself to notice.
  for (route,fd,offset,value) in [(CliStreams.stdout,1,49714414,2),
                                  (CliStreams.stderr,2,50012862,1),
                                  (CliStreams.stdout,1,51747269,2),
                                  (CliStreams.stderr,2,52010938,2)] do
    if CliStreams.check (pub.set! offset value) t.program.code route t.plan.table fd then
      throw (IO.userError "Changed CLI stream descriptor or forwarding argument")
    n := n + 1
  -- The exact package policy matters independently of graph safety.
  -- Slot 70 has a published Windows candidate. Rebuild all projection
  -- rows and edges consistently with that candidate. The view is synthetic.
  let key := Control.slotKey 70 false
  let alternate := v.bindings.map fun (k,fact,target) =>
    if k == key then (k,2,148) else (k,fact,target)
  let foreign := {v with bindings := alternate, installation := installed pub t.program alternate}
  unless v.bindings.lookup key == some (253,0) && v.offers.contains (70,148) &&
      CliInvocation.prepare foreign t.plan.live.contains do
    throw (IO.userError "Review the dormant provider control")
  if CliSelection.check pub t.program.candidates alternate || CliInvocation.receiver t foreign ||
      CliDispatch.licensed t.program alternate || accept foreign then
    throw (IO.userError "Accepted an off-target provider")
  return n+3

end Omega.Synchronization.Compiler.CliPreflight
