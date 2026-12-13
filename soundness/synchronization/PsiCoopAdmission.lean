import PsiCoopTable
import PsiCoopStep

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

structure Artifact where
  psi : V3.ProductionArtifact
  lanes : Nat
  linked : Bytes

-- The native scheduler supports exactly one physical execution lane.
-- Its only worker source is v3's verified structured decoder.
def start (a : Artifact) : Option V3.Kernel := do
  guard (a.lanes = 1 ∧ a.linked = table ∧ a.psi.input.format = .nested)
  let k ← V3.start a.psi
  guard (2 ≤ k.count ∧ k.count ≤ 16)
  return k

def Certified (a : Artifact) (k : V3.Kernel) : Prop :=
  a.lanes = 1 ∧ a.linked = table ∧ a.psi.input.format = .nested ∧
  V3.Bound a.psi k ∧ 2 ≤ k.count ∧ k.count ≤ 16

def Admitted (a : Artifact) := ∃ k, Certified a k

variable {a : Artifact} {k : V3.Kernel}

theorem start_exact : start a = some k ↔ Certified a k := by
  constructor
  · intro h
    obtain ⟨_, format, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨value, checked, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, count, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simp [guard, failure] at format count
    exact ⟨format.1, format.2.1, format.2.2, V3.start_exact.mp checked, count⟩
  · rintro ⟨lanes, bytes, fmt, bound, lo, hi⟩
    simp [start, lanes, bytes, fmt, V3.start_exact.mpr bound, lo, hi, guard]

theorem initial_ids (ok : Certified a k) : safeIds (Nested.initial k.program) := by
  obtain ⟨_, _, fmt, ⟨r, _, _, _, load⟩, _⟩ := ok
  simp only [V3.loadKernel, fmt] at load
  obtain ⟨rows, valid, rfl⟩ := Option.map_eq_some_iff.mp load
  have ids := (Nested.admit_exact.mp valid).2.1
  simp only [Nested.wellFormed, Bool.and_eq_true, List.all_eq_true] at ids
  intro i
  exact ⟨(ids.2 _ (List.get_mem rows i)).2, by simp [Nested.initial]⟩

-- One boundary per scheduling decision. No admission hypothesis or
-- precomputed schedule appears in reachability.
inductive Reachable (env : V3.AdmittedEnvironment) (a : Artifact) :
    {n : Nat} → Nested.State n → Regs → Prop where
  | launch {k : V3.Kernel} (opened : start a = some k) :
      Reachable env a (Nested.initial k.program) ⟨0, 0⟩
  | advance {n : Nat} {s : Nested.State n} {r r' : Regs} {i : Fin n} {t : Nested.Thread} {d : Bool}
      (prior : Reachable env a s r) (delivery : V3.allowed env d)
      (ran : step s r i d = some (t, r')) :
      Reachable env a (Nested.update s i t) r'

variable {n : Nat} {env : V3.AdmittedEnvironment} {s : Nested.State n} {r : Regs}

theorem refinement (path : Reachable env a s r) :
    Admitted a ∧ V3.ProductionReachable env a.psi ⟨n, s⟩ ∧ safeIds s ∧ Agrees s r := by
  induction path with
  | launch opened =>
    have cert := start_exact.mp opened
    exact ⟨⟨_, cert⟩, .launch (V3.start_exact.mpr cert.2.2.2.1), initial_ids cert,
      initial_agrees _⟩
  | @advance n s r r' i t d _ delivery ran ih =>
    obtain ⟨ok, reached, ids, agree⟩ := ih
    rw [step_exact agree ids] at ran
    obtain ⟨u, next, eq⟩ := Option.map_eq_some_iff.mp ran
    cases eq
    exact ⟨ok, .advance reached delivery next, (advance ids next).1,
      preserve agree (V3.production_safe reached).2.1
        (Nat.lt_trans (index_lt (ids i)) (by decide)) next⟩

theorem execution_admitted (path : Reachable env a s r) :
    Admitted a ∧ V3.productionAdmitted a.psi ∧ a.lanes = 1 ∧ a.linked = table := by
  obtain ⟨ok, reached, _⟩ := refinement path
  obtain ⟨_, lanes, bytes, _⟩ := ok
  exact ⟨(refinement path).1, V3.execution_admitted reached, lanes, bytes⟩

theorem stale_rejected {b : Artifact} (old : Admitted a)
    (same : a.psi.evidence = b.psi.evidence) (changed : a.psi.input ≠ b.psi.input) :
    ¬ Reachable env b s r := by
  obtain ⟨_, _, _, _, valid, _⟩ := old
  exact fun path => V3.stale_rejected ⟨_, valid⟩ same changed (refinement path).2.1

theorem missing_rejected (missing : a.psi.evidence = none) : ¬ Reachable env a s r :=
  fun path => V3.missing_rejected missing (refinement path).2.1

#print axioms start_exact
#print axioms initial_ids
#print axioms refinement
#print axioms execution_admitted
#print axioms stale_rejected
#print axioms missing_rejected

end Omega.Synchronization.Coop
