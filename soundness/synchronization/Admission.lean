import Readers
import Atomic
import Wire

namespace Omega.Synchronization.Admission

structure Body where
  id : Nat
  count : Nat
  live : Nat → Bool
  op : Nat → Atomic.Code
  call : Nat → Bool
  forward : Bool

def observes (body : Body) (i : Nat) := body.live i && Atomic.reads (body.op i)

-- Model the successful publication paths after the body shape checks.
-- A pending open check cannot publish, even when local checking succeeded.
def publish (body : Body) (trace : List Nat) (retaining replayed ok : Bool)
    (pending : UInt64) : Bool :=
  let found := Atomic.scan (observes body) body.call body.count 0 false
  Wire.closedVerdict ok pending &&
    ((!retaining && replayed && Readers.covered (Readers.readers trace) body.id) ||
      found.1 == 0 || (!retaining && !found.2 && body.forward))

-- Any live observation preserved by encoding must either be in a
-- forward-only leaf or have a matching declaration in the replay trace.
theorem published_read {body : Body} {trace retaining replayed ok pending}
    (accepted : publish body trace retaining replayed ok pending = true)
    (i : Nat) (positive : 0 < i) (within : i ≤ body.count) (live : body.live i = true)
    (address imm : Atomic.Word) (mode : address = 0 ∨ address = 65536 ∨ address = 131072)
    (atomic : 71 ≤ body.op i ∧ body.op i ≤ 75)
    (read : Atomic.observes 93 (Atomic.packed (body.op i) address imm) = true) :
    ok = true ∧ pending = 0 ∧ retaining = false ∧
    ((replayed = true ∧ body.id ∈ trace) ∨
      (body.forward = true ∧ ∀ j, 0 < j → j ≤ body.count → body.call j = false)) := by
  rw [Atomic.read_preserved _ _ _ atomic mode] at read
  have observed : observes body i = true := by simp [observes, live, read]
  unfold publish at accepted
  obtain ⟨closed, routes⟩ := Bool.and_eq_true _ _ |>.mp accepted
  obtain ⟨success, discharged⟩ := Wire.verdict_closed closed
  obtain ⟨reads, calls⟩ := Atomic.scan_covers (observes body) body.call body.count 0 false
  refine ⟨success, discharged, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at routes
  rcases routes with ((⟨⟨done, active⟩, hit⟩ | none) | ⟨⟨done, leaf⟩, forward⟩)
  · exact ⟨done, .inl ⟨active, ((Readers.scope_exact _ _).mp hit).2.2⟩⟩
  · have missing := (reads.mp none).2 i positive within
    simp [observed] at missing
  · exact ⟨done, .inr ⟨forward, (calls.mp leaf).2⟩⟩

end Omega.Synchronization.Admission
#print axioms Omega.Synchronization.Admission.published_read
