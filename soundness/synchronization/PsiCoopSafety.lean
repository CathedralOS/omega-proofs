import PsiCoopAdmission

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

variable {a : Artifact} {env : V3.AdmittedEnvironment}
variable {n : Nat} {s : Nested.State n} {r : Regs}

-- No serialization policy is baked into the proof. Every permitted v3
-- transition and every refusal has the same answer at the native boundary.
theorem lift_step (path : Reachable env a s r) {i : Fin n} {t : Nested.Thread} {d : Bool}
    (ran : Nested.next? s i d = some t) :
    step s r i d = some (t, effect r (s i).code) := by
  obtain ⟨_, _, ids, agree⟩ := refinement path
  rw [step_exact agree ids, ran]
  rfl

theorem schedules (ok : Admitted a) (snap : V3.Snapshot) :
    V3.ProductionReachable env a.psi snap ↔ ∃ r, Reachable env a snap.workers r := by
  constructor
  · intro path
    induction path with
    | launch opened =>
      obtain ⟨k, cert⟩ := ok
      have eq := Option.some.inj (opened.symm.trans (V3.start_exact.mpr cert.2.2.2.1))
      cases eq
      exact ⟨_, .launch (start_exact.mpr cert)⟩
    | advance _ allowed ran ih =>
      obtain ⟨_, prior⟩ := ih
      exact ⟨_, .advance prior allowed (lift_step prior ran)⟩
  · rintro ⟨_, path⟩
    exact (refinement path).2.1

-- The entire capacity of each lock is one. It can belong to an active
-- or suspended frame, never two workers or two frames of one worker.
theorem capacity (path : Reachable env a s r) :
    Nested.Ownership.Exclusive s ∧
    (∀ x, r.locks.getLsbD x = true ↔ ∃ i, x ∈ Nested.owned (s i)) ∧
    (∀ x, r.signals.getLsbD x = true ↔ ∃ i, x ∈ (s i).sent) := by
  obtain ⟨_, reached, _, locks, signals⟩ := refinement path
  refine ⟨(V3.production_safe reached).2.1, ?_, ?_⟩
  · intro x
    simp [locks, Nested.free]
  · intro x
    simp [signals, Nested.ready]

def Blocked (s : Nested.State n) (r : Regs) (g : Fin n → Prop) (i : Fin n) : Prop :=
  Nested.finished (s i) = false ∧ (∃ d, step s r i d = none) ∧
    match (s i).code with
    | .acquire x _ => ∃ j, g j ∧ x ∈ Nested.owned (s j)
    | _ => True

def InternalDeadlock (s : Nested.State n) (r : Regs) : Prop :=
  ∃ g : Fin n → Prop, (∃ i, g i) ∧ ∀ i, g i → Blocked s r g i

theorem deadlock_free (path : Reachable env a s r) : ¬ InternalDeadlock s r := by
  obtain ⟨_, reached, ids, agree⟩ := refinement path
  rintro ⟨g, live, closed⟩
  refine (V3.production_safe reached).1 ⟨g, live, fun i mem => ?_⟩
  have stuck := closed i mem
  cases code : (s i).code <;>
    simpa [Blocked, Nested.Blocked, step_exact agree ids, code] using stuck

theorem frames (path : Reachable env a s r) (g : Fin n → Nat → Prop)
    (closed : ∀ i k, g i k → Nested.FrameBlocked s g i k) : ∀ i k, ¬ g i k :=
  (V3.production_safe (refinement path).2.1).2.2.1 g closed

theorem enabled (path : Reachable env a s r) (d : Bool)
    (pending : ∃ i, Nested.finished (s i) = false) :
    ∃ i t r', step s r i d = some (t, r') := by
  obtain ⟨i, t, ran⟩ := (V3.production_safe (refinement path).2.1).2.2.2 d pending
  exact ⟨i, t, _, lift_step path ran⟩

theorem shorter (path : Reachable env a s r) {i : Fin n} {t : Nested.Thread} {r' : Regs} {d : Bool}
    (ran : step s r i d = some (t, r')) : fuel (Nested.update s i t) < fuel s := by
  obtain ⟨_, _, ids, agree⟩ := refinement path
  rw [step_exact agree ids] at ran
  obtain ⟨_, next, eq⟩ := Option.map_eq_some_iff.mp ran
  cases eq
  exact (advance ids next).2

#print axioms schedules
#print axioms capacity
#print axioms deadlock_free
#print axioms frames
#print axioms enabled
#print axioms shorter

end Omega.Synchronization.Coop
