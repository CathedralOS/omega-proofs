import PsiCliInvocation
import PsiCliDescriptors

namespace Omega.Synchronization.Compiler.CliPreflight

-- Negative controls use a synthetic view made from the preflight, never
-- either retained launch. Even coordinated edits to a report and its
-- dispatch must still match the independently derived bytes and plan.
def controls {src pub lock pin} (t : Ticket src pub lock pin)
    (inputs : CliInputs.Sources) : IO Nat := do
  let v := CliRust.expected t
  let accept := CliRust.check t inputs.selector
  unless CliRust.admit t inputs (some v) && !CliRust.admit t inputs none &&
      CliInvocation.prepare v t.plan.live.contains do
    throw (IO.userError "Expected exactly the calculated CLI plan")
  let mut n := 1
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
  -- rows and edges consistently with that candidate, rather than just
  -- damaging a report. This is a synthetic view, not a Rust loading path.
  let key := Control.slotKey 70 false
  let alternate := v.bindings.map fun (k,fact,target) =>
    if k == key then (k,2,148) else (k,fact,target)
  let foreign := {v with bindings := alternate, installation := installed pub t.program alternate}
  unless v.bindings.lookup key == some (253,0) && v.offers.contains (70,148) &&
      CliInvocation.prepare foreign t.plan.live.contains do
    throw (IO.userError "Review the dormant provider control")
  if CliDispatch.licensed t.program alternate || accept foreign then
    throw (IO.userError "Accepted an off-target provider")
  return n+3

end Omega.Synchronization.Compiler.CliPreflight
