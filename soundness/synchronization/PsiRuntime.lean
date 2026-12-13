import PsiCore

namespace Omega.Synchronization.Psi

variable {n : Nat}

-- Keep both the selected index and its computed successor. The queue
-- order affects the trace but never the admission check.
private def choose (s : State n) : List (Fin n) → Option (Fin n × Thread)
  | [] => none
  | i :: rest =>
    match next? s i with
    | none => choose s rest
    | some t => some (i, t)

private def finish (s : State n) : Option (State n) :=
  if (List.finRange n).all fun i => finished (s i) then some s else none

private def run : Nat → State n → Option (State n)
  | 0, s => finish s
  | fuel + 1, s =>
    match choose s (List.finRange n) with
    | none => finish s
    | some (i, t) => run fuel (update s i t)

private def remaining (s : State n) (ids : List (Fin n)) : Nat :=
  (ids.map fun i => (s i).code.length).sum

/-- Execute the first enabled instruction in worker order. A stalled
    or exhausted run can succeed only with all workers safely exited. -/
def execute (p : Program n) : Option (State n) :=
  let s := initial p
  run (remaining s (List.finRange n)) s

private theorem chosen {s : State n} {ids : List (Fin n)} {i : Fin n} {t : Thread}
    (pick : choose s ids = some (i, t)) : next? s i = some t := by
  induction ids with
  | nil => simp [choose] at pick
  | cons j ids ih =>
    cases h : next? s j with
    | none => exact ih (by simpa [choose, h] using pick)
    | some u =>
      simp [choose, h] at pick
      obtain ⟨rfl, rfl⟩ := pick
      exact h

private theorem skipped {s : State n} {ids : List (Fin n)}
    (empty : choose s ids = none) : ∀ i ∈ ids, next? s i = none := by
  induction ids with
  | nil => simp
  | cons j ids ih =>
    cases h : next? s j with
    | some u => simp [choose, h] at empty
    | none =>
      intro i mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact h
      · exact ih (by simpa [choose, h] using empty) i later

private theorem consumes {s : State n} {i : Fin n} {t : Thread}
    (step : next? s i = some t) : t.code.length < (s i).code.length := by
  simp only [next?] at step
  split at step <;> (try split at step) <;> cases step <;> simp_all

private theorem decreases {s : State n} {i : Fin n} {t : Thread}
    (step : next? s i = some t) :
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
-- Every sequence of actual advances must end, under any worker order.
theorem scheduler_terminates (states : Nat → State n) :
    ¬ ∀ k, ∃ i t, next? (states k) i = some t ∧ states (k+1) = update (states k) i t := by
  intro advances
  let work := fun k => remaining (states k) (List.finRange n)
  have smaller (k : Nat) : work (k+1) < work k := by
    obtain ⟨_, _, step, after⟩ := advances k
    unfold work
    rw [after]
    exact decreases step
  have bound (k : Nat) : work k + k ≤ work 0 := by
    induction k with
    | zero => simp
    | succ k ih => have := smaller k; omega
  have := bound (work 0 + 1)
  omega

#print axioms scheduler_terminates

theorem completes {p : Program n}
    (progress : ∀ s, Reaches p s → (∃ i, finished (s i) = false) → ∃ i t, next? s i = some t) :
    ∃ s, execute p = some s ∧ Reaches p s ∧ ∀ i, finished (s i) = true := by
  have terminal (s : State n) (path : Reaches p s) (halt : ∀ i, next? s i = none) :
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
      ∃ u, run fuel s = some u ∧ Reaches p u ∧ ∀ i, finished (u i) = true := by
    induction fuel generalizing s with
    | zero =>
      apply terminal s path
      intro i
      cases h : next? s i with
      | none => rfl
      | some t =>
        have smaller := decreases h
        omega
    | succ fuel ih =>
      rw [run]
      cases pick : choose s (List.finRange n) with
      | none => exact terminal s path (fun i => skipped pick i (by simp))
      | some pair =>
        obtain ⟨i, t⟩ := pair
        have step := chosen pick
        exact ih _ (.step path step) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (decreases step) bound))
  exact loop _ _ .start (Nat.le_refl _)

#print axioms completes

end Omega.Synchronization.Psi
