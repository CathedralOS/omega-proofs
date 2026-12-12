import PsiCore

namespace Omega.Synchronization.Psi

variable {n : Nat} {p : Program n} {s : State n}

private def project (t : Thread) : Workers.Worker :=
  ⟨t.held, t.sent, extract t.code⟩

private def snapshot (s : State n) : Workers.State n := fun i => project (s i)

private theorem free_iff (x : Nat) :
    free s x = true ↔ Workers.Free (snapshot s) x := by
  simp [free, Workers.Free, snapshot, project]

private theorem ready_iff (x : Nat) :
    ready s x = true ↔ Workers.Ready (snapshot s) x := by
  simp [ready, Workers.Ready, snapshot, project]

-- Each successful interpreter instruction is one worker step. No worker
-- other than the chosen index changes in this step.
private theorem simulate {i : Fin n} {t : Thread} (run : next? s i = some t) :
    Workers.Local (snapshot s) (project (s i)) (project t) := by
  cases code : (s i).code with
  | nil => simp [next?, code] at run
  | cons op rest =>
    cases op <;> simp [next?, code, free_iff, ready_iff] at run
    case acquire =>
      obtain ⟨available, rfl⟩ := run
      simp only [project, code, extract]
      exact .acquire available
    case release =>
      obtain ⟨owns, rfl⟩ := run
      simp only [project, code, extract]
      exact .release owns
    case publish =>
      subst t
      simp only [project, code, extract]
      exact .publish
    case wait =>
      obtain ⟨sent, rfl⟩ := run
      simp only [project, code, extract]
      exact .wait sent

private theorem reach (path : Reaches p s) :
    Workers.Reaches (canonical p) (snapshot s) := by
  induction path with
  | start => exact .start
  | @step s i t _ run ih =>
    refine .step ih i ?_ ?_
    · simpa only [snapshot, update, ↓reduceIte] using simulate run
    · intro j other
      simp [snapshot, update, other]

-- Forward simulation by itself would permit an interpreter to refuse a
-- valid step. Transfer actual refusals, including stranded returns.
private theorem refusal {g : Fin n → Prop} {i : Fin n} (stuck : Blocked s g i) :
    Workers.Blocked (snapshot s) g i := by
  cases code : (s i).code with
  | nil =>
    simpa [Blocked, finished, next?, code, Workers.Blocked, snapshot, project, extract] using stuck
  | cons op rest =>
    cases op <;>
      simp [Blocked, finished, next?, code, Workers.Blocked, snapshot, project, extract, ready_iff] at stuck ⊢
    case acquire => exact stuck.2
    case release => exact stuck
    case wait => exact stuck

theorem safe {rank : Nat → Nat} (ok : Workers.admit rank (canonical p) = true)
    (path : Reaches p s) : ¬ InternalDeadlock s := by
  rintro ⟨g, ⟨i, member⟩, closed⟩
  exact Workers.deadlock_free ok (reach path) g (fun j inside => refusal (closed j inside)) i member

-- This implication holds even for states unrelated to a checked program.
-- A lock owner is unfinished even if its instruction stream is empty.
theorem progress (ok : ¬ InternalDeadlock s) (pending : ∃ i, finished (s i) = false) :
    ∃ i t, next? s i = some t := by
  apply Classical.byContradiction
  intro noneEnabled
  apply ok
  refine ⟨fun i => finished (s i) = false, pending, ?_⟩
  intro i unfinished
  have cannot : next? s i = none := by
    cases run : next? s i with
    | none => rfl
    | some t => exact False.elim (noneEnabled ⟨i, t, run⟩)
  refine ⟨unfinished, cannot, ?_⟩
  cases code : (s i).code with
  | nil => trivial
  | cons op rest =>
    cases op <;> try trivial
    case acquire x =>
      simp [next?, code, free] at cannot
      obtain ⟨j, owns⟩ := cannot
      refine ⟨j, ?_, owns⟩
      have nonempty : (s j).held ≠ [] := by
        intro empty
        simp [empty] at owns
      simp [finished, nonempty]

#print axioms safe
#print axioms progress
end Omega.Synchronization.Psi
