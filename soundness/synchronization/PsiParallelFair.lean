import PsiParallelSafety

namespace Omega.Synchronization.Parallel
open Omega.Synchronization.Psi

variable {a : Artifact} {env : V3.AdmittedEnvironment} {n : Nat}
variable {s u : State n} {label : Option (Fin n)}

-- A failed acquisition can repeat. If the program budget does not
-- decrease, all logical workers are unchanged and any attempted
-- transition was refused. Background steps may still alter private data.
theorem accounting (path : Reachable env a s) (move : Move env a.arch s label u) :
    Coop.fuel (view u) < Coop.fuel (view s) ∨
    (view u = view s ∧ ∀ i, label = some i → ∃ d, Nested.next? (view s) i d = none) := by
  cases move with
  | preempt | background => exact .inr ⟨rfl, fun _ h => by contradiction⟩
  | @complete i t d old saved =>
    refine .inr ⟨?_, fun _ h => by contradiction⟩
    have eq : view s i = resume t d old := by simp [view, saved, project]
    rw [view_change, project, ← eq]
    funext j
    by_cases same : j = i <;> simp [Nested.update, same]
  | @issue i t d old m running _ ran =>
    have eq : view s i = t := by simp [view, running, project]
    subst t
    obtain ⟨after, actual, _⟩ := access_exact a.arch s.mem i (view s i)
    rw [actual] at ran
    cases Option.some.inj ran
    have agreement := attempt_exact path i d
    unfold attempt at agreement
    rw [view_change, project, resume, agreement]
    cases h : Nested.next? (view s) i d with
    | some t => exact .inl (Coop.advance (refinement path).ids h).2
    | none =>
      refine .inr ⟨?_, fun j same => ?_⟩
      · funext j
        by_cases same : j = i <;> simp [Nested.update, same]
      · cases same
        exact ⟨d, h⟩

private theorem least (f : Nat → Nat) : ∃ k, ∀ j, f k ≤ f j := by
  have find (b : Nat) (h : ∃ j, f j ≤ b) : ∃ k, ∀ j, f k ≤ f j := by
    induction b with
    | zero =>
      obtain ⟨k, le⟩ := h
      exact ⟨k, fun _ => Nat.le_trans le (Nat.zero_le _)⟩
    | succ b ih =>
      by_cases lower : ∃ j, f j ≤ b
      · exact ih lower
      · obtain ⟨k, le⟩ := h
        exact ⟨k, fun j => Nat.le_trans le (Nat.lt_of_not_ge (fun hj => lower ⟨j, hj⟩))⟩
  exact find (f 0) ⟨0, Nat.le_refl _⟩

-- Delivery can change the successor of an IRQ, but never whether
-- a worker has a transition at all.
private theorem independent (s : Nested.State n) (i : Fin n) (d : Bool)
    (stuck : Nested.next? s i d = none) : Nested.next? s i false = none := by
  cases h : (s i).code <;> simp [Nested.next?, Nested.step, h] at stuck ⊢ <;>
    first | assumption | split at stuck <;> contradiction

-- Service is an explicit OS contract, not a premise of deadlock freedom.
-- Every suffix must service each worker at least once or find it returned.
def Fair (states : Nat → State n) (labels : Nat → Option (Fin n)) : Prop :=
  ∀ k i, ∃ j, k ≤ j ∧
    (labels j = some i ∨ Nested.finished (view (states j) i) = true)

theorem fair_completion (states : Nat → State n) (labels : Nat → Option (Fin n))
    (first : Reachable env a (states 0))
    (event : ∀ j, Move env a.arch (states j) (labels j) (states (j+1)))
    (fair : Fair states labels) :
    ∃ k, ∀ j, k ≤ j → ∀ i, Nested.finished (view (states j) i) = true := by
  have path (j : Nat) : Reachable env a (states j) := by
    induction j with
    | zero => exact first
    | succ j ih => exact .next ih (event j)
  let work := fun j => Coop.fuel (view (states j))
  obtain ⟨k, min⟩ := least work
  have stable (j : Nat) (ge : k ≤ j) : view (states j) = view (states k) := by
    induction ge with
    | refl => rfl
    | @step j ge ih =>
      rcases accounting (path j) (event j) with drop | same
      · rw [ih] at drop
        exact False.elim (Nat.not_lt_of_ge (min (j+1)) drop)
      · exact same.1.trans ih
  refine ⟨k, fun j ge i => ?_⟩
  rw [stable j ge]
  cases done : Nested.finished (view (states k) i) with
  | true => rfl
  | false =>
    have safe := V3.production_safe (refinement (path k)).path
    obtain ⟨w, t, ran⟩ := safe.2.2.2 false ⟨i, done⟩
    change Nested.next? (view (states k)) w false = some t at ran
    obtain ⟨later, gt, served⟩ := fair k w
    rcases served with chosen | finished
    · rcases accounting (path later) (event later) with drop | same
      · rw [stable later gt] at drop
        exact False.elim (Nat.not_lt_of_ge (min (later+1)) drop)
      obtain ⟨d, stuck⟩ := same.2 w chosen
      rw [stable later gt] at stuck
      rw [independent _ _ _ stuck] at ran
      contradiction
    · rw [stable later gt] at finished
      cases code : (view (states k) w).code <;>
        simp [Nested.finished, code] at finished
      simp [Nested.next?, Nested.step, code, finished.2] at ran

#print axioms accounting
#print axioms fair_completion


-- One scheduling quantum of useful service ends at the loop guard of
-- a worker. Pending private replies must be consumed to get there.
def Service (states : Nat → State n) (labels : Nat → Option (Fin n)) : Prop :=
  ∀ k i, ∃ j t, k ≤ j ∧ (states j).workers i = .active t ∧
    (Nested.finished t = true ∨ labels j = some i)

def Returned (s : State n) (i : Fin n) : Prop :=
  ∃ t, s.workers i = .active t ∧ Nested.finished t = true

theorem service_fair {states : Nat → State n} {labels : Nat → Option (Fin n)}
    (service : Service states labels) : Fair states labels := by
  intro k i
  obtain ⟨j, t, ge, eq, done⟩ := service k i
  refine ⟨j, ge, ?_⟩
  simpa [view, eq, project, or_comm] using done

private theorem stays_returned (event : Move env a.arch s label u)
    (guarded : ∀ i, label = some i → Nested.finished (view s i) = false)
    {i : Fin n} (done : Returned s i) : Returned u i := by
  obtain ⟨t, eq, finished⟩ := done
  refine ⟨t, ?_, finished⟩
  cases event with
  | preempt | background => exact eq
  | @complete j _ _ _ saved =>
    have ne : i ≠ j := by rintro rfl; rw [eq] at saved; contradiction
    simp [change, ne, eq]
  | @issue j _ _ _ _ _ _ _ =>
    have ne : i ≠ j := by
      rintro rfl
      have h := guarded _ rfl
      simp [view, eq, project, finished] at h
    simp [change, ne, eq]

-- Includes the last private return of every worker. Joining OS threads
-- and printing the combined result remain host operations.
theorem workers_return (states : Nat → State n) (labels : Nat → Option (Fin n))
    (first : Reachable env a (states 0))
    (event : ∀ j, Move env a.arch (states j) (labels j) (states (j+1)))
    (guarded : ∀ j i, labels j = some i → Nested.finished (view (states j) i) = false)
    (service : Service states labels) :
    ∃ k, ∀ j, k ≤ j → ∀ i, Returned (states j) i := by
  obtain ⟨k, done⟩ := fair_completion states labels first event (service_fair service)
  have all (m : Nat) : ∃ l, ∀ j, l ≤ j → ∀ i : Fin n, i.val < m → Returned (states j) i := by
    induction m with
    | zero => exact ⟨0, fun _ _ i h => False.elim (Nat.not_lt_zero i.val h)⟩
    | succ m ih =>
      obtain ⟨l, before⟩ := ih
      by_cases bound : m < n
      · let w : Fin n := ⟨m, bound⟩
        obtain ⟨r, t, ge, eq, _⟩ := service k w
        have ready : Returned (states r) w := ⟨t, eq, by
          simpa [view, eq, project] using done r ge w⟩
        refine ⟨max l r, fun j later i lt => ?_⟩
        obtain ⟨hl, hr⟩ := Nat.max_le.mp later
        by_cases small : i.val < m
        · exact before j hl i small
        have same : i = w := Fin.ext (by simp [w]; omega)
        rw [same]
        clear later hl
        induction hr with
        | refl => exact ready
        | step _ ih => exact stays_returned (event _) (guarded _) ih
      · exact ⟨l, fun j ge i _ => before j ge i (by omega)⟩
  obtain ⟨l, h⟩ := all n
  exact ⟨l, fun j ge i => h j ge i i.isLt⟩

#print axioms service_fair
#print axioms workers_return

end Omega.Synchronization.Parallel
