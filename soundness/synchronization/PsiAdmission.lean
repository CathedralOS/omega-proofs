import PsiImage
import PsiRefinement
import PsiRuntime

namespace Omega.Synchronization.Psi

theorem omega_deadlock_free (p : Executable) (h : admitted p) :
    ∀ s, Reachable p s → ¬ InternalDeadlock s := by
  simp only [admitted, check, Bool.and_eq_true] at h
  exact fun _ path => safe h.2 path

theorem omega_completes (p : Executable) (h : admitted p) :
    ∃ s, execute (program p.code) = some s ∧ Reachable p s ∧ ∀ i, finished (s i) = true :=
  completes fun s path => progress (omega_deadlock_free p h s path)

-- The only runnable entry point takes the reference and the two byte
-- strings once. The scheduler consumes the very rows returned by load.
def launch (reference : Rows) (image cert : Bytes) : Bool :=
  match load reference image cert with
  | none => false
  | some p => (execute (program p.code)).isSome

theorem launch_iff (reference : Rows) (image cert : Bytes) :
    launch reference image cert = true ↔
      ∃ p, load reference image cert = some p ∧
        p.code = reference ∧ encode p.code = image ∧ p.certificate = cert ∧
        (∀ s, Reachable p s → ¬ InternalDeadlock s) ∧
        (∃ s, execute (program p.code) = some s ∧ Reachable p s ∧ ∀ i, finished (s i) = true) := by
  unfold launch
  cases h : load reference image cert with
  | none => simp
  | some p =>
    obtain ⟨same, bytes, ranks, ok⟩ := validated h
    have done := omega_completes p ok
    constructor
    · exact fun _ => ⟨p, rfl, same, bytes, ranks, omega_deadlock_free p ok, done⟩
    · obtain ⟨s, run, _⟩ := done
      simp [run]

-- Acceptance is exact. Even a different, independently safe program is
-- rejected when it replaces or omits a reference operation.
theorem launch_exact (reference : Rows) (image cert : Bytes) :
    launch reference image cert = true ↔
      encode reference = image ∧ admitted ⟨reference, cert⟩ := by
  rw [launch_iff]
  constructor
  · rintro ⟨p, loaded, same, bytes, ranks, _⟩
    have ok := (validated loaded).2.2.2
    cases p
    simp_all
  · rintro ⟨rfl, ok⟩
    have valid : wellFormed reference = true := by
      simp only [admitted, check, Bool.and_eq_true] at ok
      exact ok.1.1
    refine ⟨⟨reference, cert⟩, ?_, rfl, rfl, rfl, omega_deadlock_free _ ok, omega_completes _ ok⟩
    simp [load, roundtrip valid, show check ⟨reference, cert⟩ = true from ok]

#print axioms launch_exact
#print axioms omega_deadlock_free
#print axioms omega_completes
#print axioms launch_iff
end Omega.Synchronization.Psi
