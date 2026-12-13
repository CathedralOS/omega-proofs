import PsiGate

namespace Omega.Synchronization.Psi.V3

-- The two command-line policies are special cases of arbitrary delivery.
-- Worker choice is unconstrained in every environment.
inductive AdmittedEnvironment where
  | fixed (deliver : Bool)
  | arbitrary

def allowed : AdmittedEnvironment → Bool → Prop
  | .fixed b, d => d = b
  | .arbitrary, _ => True

structure Snapshot where
  count : Nat
  workers : Nested.State count

-- There is no serialized program counter or host reply at this interface.
-- The only initial state is computed by the same start used in run.
inductive ProductionReachable (env : AdmittedEnvironment) (p : ProductionArtifact) :
    Snapshot → Prop where
  | launch {k : Kernel} (opened : start p = some k) :
      ProductionReachable env p ⟨k.count, Nested.initial k.program⟩
  | advance {n : Nat} {s : Nested.State n} {i : Fin n} {t : Nested.Thread} {d : Bool}
      (path : ProductionReachable env p ⟨n, s⟩)
      (delivery : allowed env d) (step : Nested.next? s i d = some t) :
      ProductionReachable env p ⟨n, Nested.update s i t⟩

def InternalDeadlock (s : Snapshot) := Nested.InternalDeadlock s.workers

def Origin (p : ProductionArtifact) (s : Snapshot) : Prop :=
  ∃ program : Nested.Program s.count,
    start p = some ⟨s.count, program⟩ ∧ Identity p.input ⟨s.count, program⟩ ∧
    Nested.Reaches program s.workers

variable {p : ProductionArtifact} {env : AdmittedEnvironment} {s : Snapshot}

theorem origin (path : ProductionReachable env p s) : Origin p s := by
  induction path with
  | launch opened => exact ⟨_, opened, (start_safe opened).1, .start⟩
  | advance _ _ step ih =>
    obtain ⟨program, opened, same, before⟩ := ih
    exact ⟨program, opened, same, .step before step⟩

theorem execution_admitted (path : ProductionReachable env p s) :
    productionAdmitted p := by
  obtain ⟨_, opened, _⟩ := origin path
  exact ⟨_, start_exact.mp opened⟩

theorem reachable_iff (env : AdmittedEnvironment) (p : ProductionArtifact) :
    (∃ s, ProductionReachable env p s) ↔ productionAdmitted p := by
  constructor
  · rintro ⟨_, path⟩
    exact execution_admitted path
  · rintro ⟨k, ok⟩
    exact ⟨_, .launch (start_exact.mpr ok)⟩

theorem stale_rejected {q : ProductionArtifact}
    (old : productionAdmitted p) (same : p.evidence = q.evidence)
    (changed : p.input ≠ q.input) : ¬ ProductionReachable env q s :=
  fun path => changed (no_substitution same old (execution_admitted path))

theorem missing_rejected (missing : p.evidence = none) : ¬ ProductionReachable env p s := by
  intro path
  obtain ⟨_, _, _, _, present, _⟩ := execution_admitted path
  simp [missing] at present

-- No admission premise. Every reachable state has a checked origin.
theorem production_safe (path : ProductionReachable env p s) :
    ¬ InternalDeadlock s ∧ Nested.Ownership.Exclusive s.workers ∧
    (∀ g, (∀ i k, g i k → Nested.FrameBlocked s.workers g i k) → ∀ i k, ¬ g i k) ∧
    (∀ d, (∃ i, Nested.finished (s.workers i) = false) →
      ∃ i t, Nested.next? s.workers i d = some t) := by
  obtain ⟨program, opened, _, reached⟩ := origin path
  obtain ⟨_, _, checked⟩ := start_safe opened
  exact ⟨Nested.deadlock_free checked reached, Nested.Ownership.exclusive reached,
    Nested.no_blocked_frames checked reached, fun d => Nested.progress d checked reached⟩

theorem production_deadlock_free (p : ProductionArtifact) (_h : productionAdmitted p)
    (env : AdmittedEnvironment) :
    ∀ s, ProductionReachable env p s → ¬ InternalDeadlock s :=
  fun _ path => (production_safe path).1

-- The compiled runner consumes exactly the immutable value returned by
-- start. There is no second read of a path or fallback to a raw interpreter.
def run (p : ProductionArtifact) (deliver : Bool) : Option Snapshot := do
  let k ← start p
  let workers ← Nested.execute k.program deliver
  return ⟨k.count, workers⟩

theorem run_safe {deliver : Bool} (done : run p deliver = some s) :
    productionAdmitted p ∧ ProductionReachable .arbitrary p s ∧
    (∀ i, Nested.finished (s.workers i) = true) := by
  obtain ⟨k, opened, rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨workers, executed, value⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj value
  obtain ⟨_, _, checked⟩ := start_safe opened
  obtain ⟨_, same, path, finished⟩ := Nested.completes deliver
    (fun _ reached => Nested.progress deliver checked reached)
  cases Option.some.inj (same.symm.trans executed)
  refine ⟨⟨_, start_exact.mp opened⟩, ?_, finished⟩
  clear done executed rest value same finished
  induction path with
  | start => exact .launch opened
  | step _ step ih => exact .advance ih trivial step

theorem run_iff (p : ProductionArtifact) (deliver : Bool) :
    (∃ s, run p deliver = some s) ↔ productionAdmitted p := by
  constructor
  · rintro ⟨s, done⟩
    exact (run_safe done).1
  · rintro ⟨k, valid⟩
    have opened := start_exact.mpr valid
    obtain ⟨_, _, checked⟩ := start_safe opened
    obtain ⟨_, done, _⟩ := Nested.completes deliver
      (fun _ reached => Nested.progress deliver checked reached)
    simp [run, opened, done]

#print axioms origin
#print axioms execution_admitted
#print axioms reachable_iff
#print axioms stale_rejected
#print axioms missing_rejected
#print axioms production_safe
#print axioms production_deadlock_free
#print axioms run_safe
#print axioms run_iff
end Omega.Synchronization.Psi.V3
