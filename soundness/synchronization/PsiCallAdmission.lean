import PsiCallPackage

namespace Omega.Synchronization.Compiler.CallAdmission
open Hosted Hosted.Link Serial Cursor

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
  {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {ms : List Control.Description} {vm : List Vm.Lowered} {src : CallPackage.Bundle}

-- A publication can be compared before either invocation. No provider
-- choices are needed for the source graph. This grants no launch ticket.
def translation (src : CallPackage.Bundle) (entry : Nat)
    (ms : List Control.Description) : Option CallIsolation.Graph := do
  let g ← CallPackage.extract src
  guard (entry = 1 ∧ (ms.map Control.Description.id).Nodup)
  guard (ms.all fun m => !m.declaration)
  guard (CallIsolation.check g entry (Control.link [] ms))
  return g

theorem publishes {entry g} (ok : translation src entry ms = some g) :
    CallPackage.extract src = some g ∧ entry = 1 ∧
    (ms.map Control.Description.id).Nodup ∧
    (∀ m ∈ ms, m.declaration = false) ∧
    CallIsolation.check g entry (Control.link [] ms) = true := by
  obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, root, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, declared, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, matchesCode, result⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj result
  simp [guard, failure] at root declared matchesCode
  exact ⟨read, root.1, root.2, declared, matchesCode⟩

-- The ordinary installation and VM ticket are prerequisites. Neither a
-- source file nor a call graph can stand in for a missing certificate.
structure Ticket (src : CallPackage.Bundle)
    (c : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (ms : List Control.Description) (vm : List Vm.Lowered) where
  graph : CallIsolation.Graph
  published : translation src c.val.entry ms = some graph
  control : Control.check c ms vm = true
  closed : CallIsolation.check graph c.val.entry (Control.link table ms) = true

def issue (src : CallPackage.Bundle)
    (checked : { proof : Mandatory.CertifiedPsi q bs offers catalog table capture live //
      Control.check proof ms vm = true }) : Option (Ticket src checked.val ms vm) :=
  match h : translation src checked.val.val.entry ms with
  | none => none
  | some g =>
    if ok : CallIsolation.check g checked.val.val.entry (Control.link table ms) = true then
      some ⟨g, h, checked.property, ok⟩
    else none

-- Source and installed executions have precisely the same reachable
-- configurations. No event trace or bound on calls or pauses is used.
theorem all_runs (env : Environment) (t : Ticket src c ms vm) :
    let code := Control.link table ms
    CallPackage.Projects src t.graph ∧
    Mandatory.launch q bs offers catalog table capture live = some c.val ∧
    capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = 1 ∧
    Vm.ManifestReach c env code vm (initial code 1) ∧
    (∀ s, Vm.ManifestReach c env code vm s ↔ CallIsolation.Run c env t.graph s) ∧
    ∀ s, Vm.ManifestReach c env code vm s →
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered ∧
      (s.mode = .running ∨ s.mode = .paused) ∧
      fetch code s.pc = fetch (CallIsolation.code t.graph) s.pc ∧
      (∀ pc ∈ s.saved, pc.machine ∈ t.graph.map Prod.fst ∧
        fetch code pc = fetch (CallIsolation.code t.graph) pc) ∧
      ∀ u, step code u s = step (CallIsolation.code t.graph) u s := by
  obtain ⟨projected, selected, _⟩ := publishes t.published
  obtain ⟨launched, start, equiv, safe⟩ := Control.all_runs env (ms := ms) (vm := vm) ⟨c, t.control⟩
  obtain ⟨installed, bytes, entry, _⟩ := Control.replay_safe t.control start
  refine ⟨CallPackage.complete projected, launched, installed, bytes, entry.trans selected,
    ?_, ?_, ?_⟩
  · rw [← selected]; exact start
  · intro s
    rw [equiv s, CallIsolation.reach_iff t.closed]
    exact ⟨And.right, fun path => ⟨(run_refines ((equiv _).mp start)).1, path⟩⟩
  · intro s path
    obtain ⟨stop, internal, reentered⟩ := safe s path
    obtain ⟨_, pc, saved, mode, move, _⟩ := CallIsolation.invariant t.closed ((equiv s).mp path)
    exact ⟨stop, internal, reentered, mode, pc, saved, move⟩

#print axioms publishes
#print axioms all_runs

end Omega.Synchronization.Compiler.CallAdmission
