import PsiNested

namespace Omega.Synchronization.Psi.Nested

variable {n : Nat}

-- Keep both the selected index and its computed successor. The queue
-- order affects the trace but never the admission check.
private def choose (deliver : Bool) (s : State n) : List (Fin n) → Option (Fin n × Thread)
  | [] => none
  | i :: rest =>
    match next? s i deliver with
    | none => choose deliver s rest
    | some t => some (i, t)

private def finish (s : State n) : Option (State n) :=
  if (List.finRange n).all fun i => finished (s i) then some s else none

private def run (deliver : Bool) : Nat → State n → Option (State n)
  | 0, s => finish s
  | fuel + 1, s =>
    match choose deliver s (List.finRange n) with
    | none => finish s
    | some (i, t) => run deliver fuel (update s i t)

-- Both arms of a try and both subtrees of a call or interrupt count.
-- Entering a body moves the continuation to the stack. Popping that
-- frame consumes the body's return node. A skipped arm costs no steps.
private def treeCost : Code → Nat
  | .ret => 1
  | .acquire _ k | .release _ k | .publish _ k | .wait _ k => treeCost k + 1
  | .callback _ a b | .irq _ a b | .attempt _ a b => treeCost a + treeCost b + 1

private def threadCost (t : Thread) : Nat :=
  treeCost t.code + (t.stack.map fun f => treeCost f.resume).sum

private def remaining (s : State n) (ids : List (Fin n)) : Nat :=
  (ids.map fun i => threadCost (s i)).sum

/-- Execute the first enabled instruction in worker order. A stalled
    or exhausted run can succeed only with all workers safely exited. -/
def execute (p : Program n) (deliver : Bool) : Option (State n) :=
  let s := initial p
  run deliver (remaining s (List.finRange n)) s

private theorem chosen {deliver : Bool} {s : State n} {ids : List (Fin n)} {i : Fin n} {t : Thread}
    (pick : choose deliver s ids = some (i, t)) : next? s i deliver = some t := by
  induction ids with
  | nil => simp [choose] at pick
  | cons j ids ih =>
    cases h : next? s j deliver with
    | none => exact ih (by simpa [choose, h] using pick)
    | some u =>
      simp [choose, h] at pick
      obtain ⟨rfl, rfl⟩ := pick
      exact h

private theorem skipped {deliver : Bool} {s : State n} {ids : List (Fin n)}
    (empty : choose deliver s ids = none) : ∀ i ∈ ids, next? s i deliver = none := by
  induction ids with
  | nil => simp
  | cons j ids ih =>
    cases h : next? s j deliver with
    | some u => simp [choose, h] at empty
    | none =>
      intro i mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact h
      · exact ih (by simpa [choose, h] using empty) i later

private theorem consumes {s : State n} {i : Fin n} {t : Thread} {deliver : Bool}
    (ran : next? s i deliver = some t) : threadCost t < threadCost (s i) := by
  unfold next? at ran
  cases active : s i with
  | mk held sent code stack =>
    rw [active] at ran
    cases code <;> simp only [step] at ran
    case ret =>
      cases stack with
      | nil => contradiction
      | cons f fs =>
        dsimp only at ran
        split at ran <;> cases ran
        simp [threadCost, treeCost]
    all_goals
      (try split at ran)
      all_goals cases ran
      all_goals simp [threadCost, treeCost, enter]
      all_goals omega

private theorem decreases {deliver : Bool} {s : State n} {i : Fin n} {t : Thread}
    (step : next? s i deliver = some t) :
    remaining (update s i t) (List.finRange n) < remaining s (List.finRange n) := by
  have aux (ids : List (Fin n)) :
      remaining (update s i t) ids + (if i ∈ ids then 1 else 0) ≤ remaining s ids := by
    induction ids with
    | nil => simp [remaining]
    | cons j ids ih =>
      have shorter := consumes step
      simp only [remaining, List.map_cons, List.sum_cons, List.mem_cons] at ih ⊢
      by_cases same : j = i
      · subst j
        simp [update] at ih ⊢
        omega
      · simp [update, same, Ne.symm same] at ih ⊢
        omega
  simpa [Nat.lt_iff_add_one_le] using aux (List.finRange n)

-- This measure is independent of the driver's first-enabled policy.
-- Every sequence of actual advances must end, under any worker order
-- and even if the interrupt delivery decision changes at each step.
theorem scheduler_terminates (states : Nat → State n) :
    ¬ ∀ k, ∃ i t deliver, next? (states k) i deliver = some t ∧ states (k+1) = update (states k) i t := by
  intro advances
  let work := fun k => remaining (states k) (List.finRange n)
  have smaller (k : Nat) : work (k+1) < work k := by
    obtain ⟨_, _, _, step, after⟩ := advances k
    unfold work
    rw [after]
    exact decreases step
  have bound (k : Nat) : work k + k ≤ work 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := smaller k
      omega
  have := bound (work 0 + 1)
  omega

#print axioms scheduler_terminates

theorem completes {p : Program n} (deliver : Bool)
    (progress : ∀ s, Reaches p s → (∃ i, finished (s i) = false) → ∃ i t, next? s i deliver = some t) :
    ∃ s, execute p deliver = some s ∧ Reaches p s ∧ ∀ i, finished (s i) = true := by
  have terminal (s : State n) (path : Reaches p s) (halt : ∀ i, next? s i deliver = none) :
      ∃ u, finish s = some u ∧ Reaches p u ∧ ∀ i, finished (u i) = true := by
    have done (i : Fin n) : finished (s i) = true := by
      cases h : finished (s i) with
      | true => rfl
      | false =>
        obtain ⟨j, t, step⟩ := progress s path ⟨i, h⟩
        simp [halt] at step
    exact ⟨s, by simp [finish, done], path, done⟩
  have loop (fuel : Nat) (s : State n) (path : Reaches p s)
      (bound : remaining s (List.finRange n) ≤ fuel) :
      ∃ u, run deliver fuel s = some u ∧ Reaches p u ∧ ∀ i, finished (u i) = true := by
    induction fuel generalizing s with
    | zero =>
      apply terminal s path
      intro i
      cases h : next? s i deliver with
      | none => rfl
      | some t =>
        have smaller := decreases h
        omega
    | succ fuel ih =>
      rw [run]
      cases pick : choose deliver s (List.finRange n) with
      | none => exact terminal s path (fun i => skipped pick i (by simp))
      | some pair =>
        obtain ⟨i, t⟩ := pair
        have step := chosen pick
        exact ih _ (.step path step) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (decreases step) bound))
  exact loop _ _ .start (Nat.le_refl _)

#print axioms completes

end Omega.Synchronization.Psi.Nested
