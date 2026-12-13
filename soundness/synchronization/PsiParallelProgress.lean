import PsiParallelFair

namespace Omega.Synchronization.Parallel
open Omega.Synchronization.Psi

variable {n : Nat} {a : Artifact} {env : V3.AdmittedEnvironment}
variable {s : State n} {i : Fin n} {d : Bool} {t : Nested.Thread}

private theorem issue_step (path : Reachable env a s)
    (active : s.workers i = .active (view s i)) (deliver : V3.allowed env d)
    (ran : Nested.next? (view s) i d = some t) :
    ∃ u, Move env a.arch s (some i) u ∧ view u = Nested.update (view s) i t := by
  obtain ⟨m, event, _⟩ := access_exact a.arch s.mem i (view s i)
  refine ⟨_, .issue active deliver event, ?_⟩
  have reply := (attempt_exact path i d).trans ran
  unfold attempt at reply
  rw [view_change, project, resume, reply, Option.getD_some]

-- An outstanding private return can always be retired locally before
-- issuing the next operation. Neither step needs another worker to run.
theorem lift_step (path : Reachable env a s) (deliver : V3.allowed env d)
    (ran : Nested.next? (view s) i d = some t) :
    ∃ u, Reachable env a u ∧ view u = Nested.update (view s) i t := by
  cases worker : s.workers i with
  | active x =>
    have active : s.workers i = .active (view s i) := by simp [view, worker, project]
    obtain ⟨_, event, result⟩ := issue_step path active deliver ran
    exact ⟨_, .next path event, result⟩
  | returning x b old =>
    let r := change s i (.active (resume x b old)) s.mem
    have retire : Reachable env a r := .next path (.complete worker)
    have same : view r = view s := by
      funext j
      by_cases eq : j = i <;> simp [r, view, change, eq, worker, project]
    have active : r.workers i = .active (view r i) := by simp [r, change, view, project]
    rw [← same] at ran
    obtain ⟨_, event, result⟩ := issue_step retire active deliver ran
    exact ⟨_, .next retire event, by rw [result, same]⟩

theorem schedules (ok : Admitted a) (snap : V3.Snapshot) :
    V3.ProductionReachable env a.psi snap ↔
      ∃ s : State snap.count, Reachable env a s ∧ view s = snap.workers := by
  constructor
  · intro path
    induction path with
    | launch opened =>
      obtain ⟨k, cert⟩ := ok
      have eq := Option.some.inj (opened.symm.trans (V3.start_exact.mpr cert.2.2.1))
      cases eq
      exact ⟨_, .launch (start_exact.mpr cert), rfl⟩
    | @advance n workers i t d _ allowed ran ih =>
      obtain ⟨s, prior, same⟩ := ih
      change State n at s
      change view s = workers at same
      subst workers
      exact lift_step prior allowed ran
  · rintro ⟨s, path, same⟩
    cases snap
    simp only at same
    exact same ▸ (refinement path).path

theorem progress (path : Reachable env a s) (deliver : V3.allowed env d)
    (pending : ∃ i, Nested.finished (view s i) = false) :
    ∃ u : State n, Reachable env a u ∧ Coop.fuel (view u) < Coop.fuel (view s) := by
  obtain ⟨i, t, ran⟩ := (V3.production_safe (refinement path).path).2.2.2 d pending
  obtain ⟨u, reach, eq⟩ := lift_step path deliver ran
  exact ⟨u, reach, by rw [eq]; exact (Coop.advance (refinement path).ids ran).2⟩

#print axioms lift_step
#print axioms schedules
#print axioms progress

end Omega.Synchronization.Parallel
