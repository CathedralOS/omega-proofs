namespace Omega.Synchronization.Psi.Portable

-- The decoder supplies the entire machine table in one-based ID order.
-- Every row contains just the consecutive unit calls before its return.
abbrev Graph := List (List Nat)

def certify (graph : Graph) : Bool :=
  decide (1 ≤ graph.length ∧ graph.length ≤ 16) &&
    (List.finRange graph.length).all fun i =>
      let calls := graph[i]
      decide (calls.length ≤ 2) &&
        calls.all fun target => decide (i.val + 1 < target ∧ target ≤ graph.length)

structure Frame where
  id : Nat
  pending : List Nat
  deriving Repr

abbrev Stack := List Frame

inductive Outcome where
  | advance (after : Stack)
  | returned
  | fault
  deriving Repr

def entry (graph : Graph) : Stack := [⟨1, graph.headD []⟩]

-- Calling saves the unexecuted suffix. Returning pops exactly one frame.
-- The machine fetches the callee directly from the same table it runs.
def step (graph : Graph) : Stack → Outcome
  | [] => .returned
  | ⟨_, []⟩ :: rest => .advance rest
  | ⟨caller, target :: later⟩ :: rest =>
    if target = 0 then .fault
    else match graph[target - 1]? with
      | none => .fault
      | some calls => .advance (⟨target, calls⟩ :: ⟨caller, later⟩ :: rest)

inductive Reaches (graph : Graph) : Stack → Prop where
  | start : Reaches graph (entry graph)
  | step {before after : Stack} (path : Reaches graph before)
      (ran : step graph before = .advance after) : Reaches graph after

-- A call pays one step to enter and reserves enough work for at most
-- two further calls and a return. Suspended siblings keep their budget.
private def callCost : Nat → Nat
  | 0 => 2
  | k + 1 => 2 * callCost k + 2

private def work (graph : Graph) : Stack → Nat
  | [] => 0
  | f :: fs =>
    f.pending.length * callCost (graph.length - f.id) + 1 + work graph fs

private def run (graph : Graph) : Nat → Stack → Bool
  | 0, stack => stack.isEmpty
  | fuel + 1, stack =>
    match step graph stack with
    | .returned => true
    | .fault => false
    | .advance after => run graph fuel after

def execute (graph : Graph) : Bool :=
  certify graph && run graph (work graph (entry graph)) (entry graph)

variable {graph : Graph} {stack : Stack}

private def valid (graph : Graph) (f : Frame) : Prop :=
  f.pending.length ≤ 2 ∧ ∀ t ∈ f.pending, f.id < t ∧ t ≤ graph.length

private def invariant (graph : Graph) (stack : Stack) : Prop :=
  ∀ f ∈ stack, valid graph f

private theorem row_valid (ok : certify graph = true) (i : Nat) (bound : i < graph.length) :
    valid graph ⟨i+1, graph[i]⟩ := by
  simp only [certify, Bool.and_eq_true] at ok
  have row := List.all_eq_true.mp ok.2
    ⟨i, bound⟩ (List.mem_finRange _)
  simpa [valid, List.all_eq_true] using row

private theorem initial (ok : certify graph = true) : invariant graph (entry graph) := by
  have size : 0 < graph.length := by
    simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1
  have first := row_valid ok 0 size
  cases graph with
  | nil => contradiction
  | cons calls rest => simpa [invariant, entry] using first

private theorem cheaper {i j : Nat} (h : i < j) : 2 * callCost i + 2 ≤ callCost j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [callCost]
    by_cases eq : i = j
    · subst i
      exact Nat.le_refl _
    · have := ih (by omega)
      omega

private theorem advance (ok : certify graph = true) {f : Frame} {fs : Stack}
    (good : invariant graph (f :: fs)) :
    ∃ after, step graph (f :: fs) = .advance after ∧ invariant graph after ∧
      work graph after < work graph (f :: fs) := by
  obtain ⟨caller, calls⟩ := f
  simp only [invariant, List.forall_mem_cons] at good
  cases calls with
  | nil => exact ⟨fs, rfl, good.2, by simp [work]⟩
  | cons target later =>
    obtain ⟨before, inside⟩ := good.1.2 target (by simp)
    change caller < target at before
    have positive : target ≠ 0 := by omega
    have bound : target - 1 < graph.length := by omega
    have callee : valid graph ⟨target, graph[target - 1]⟩ := by
      simpa [Nat.sub_add_cancel (show 1 ≤ target by omega)] using row_valid ok (target - 1) bound
    have callerOk : valid graph ⟨caller, later⟩ := by
      have size := good.1.1
      simp only [List.length_cons] at size
      exact ⟨by dsimp; omega, fun x h => good.1.2 x (.tail _ h)⟩
    refine ⟨⟨target, graph[target - 1]⟩ :: ⟨caller, later⟩ :: fs, ?_, ?_, ?_⟩
    · simp [step, positive, List.getElem?_eq_getElem bound]
    · simp only [invariant, List.forall_mem_cons]
      exact ⟨callee, callerOk, good.2⟩
    · have smaller := cheaper (i := graph.length - target) (j := graph.length - caller) (by omega)
      have cost := Nat.mul_le_mul_right (callCost (graph.length - target)) callee.1
      simp only [work, List.length_cons, Nat.succ_mul] at cost ⊢
      omega

private theorem reachable (ok : certify graph = true) (path : Reaches graph stack) :
    invariant graph stack := by
  induction path with
  | start => exact initial ok
  | @step before after _ ran ih =>
    cases before with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨_, moved, good, _⟩ := advance ok ih
      rw [moved] at ran
      cases ran
      exact good

theorem progress (ok : certify graph = true) (path : Reaches graph stack) :
    (∃ after, step graph stack = .advance after) ∨ step graph stack = .returned := by
  cases stack with
  | nil => exact .inr rfl
  | cons f fs =>
    obtain ⟨after, ran, _⟩ := advance ok (reachable ok path)
    exact .inl ⟨after, ran⟩

theorem terminates (ok : certify graph = true) (states : Nat → Stack)
    (path : Reaches graph (states 0)) :
    ¬ ∀ i, step graph (states i) = .advance (states (i+1)) := by
  intro advances
  have bound (i : Nat) :
      Reaches graph (states i) ∧ work graph (states i) + i ≤ work graph (states 0) := by
    induction i with
    | zero => exact ⟨path, Nat.le_refl _⟩
    | succ i ih =>
      have ran := advances i
      refine ⟨.step ih.1 ran, ?_⟩
      have good := reachable ok ih.1
      have prior := ih.2
      cases here : states i with
      | nil =>
        rw [here] at ran
        contradiction
      | cons f fs =>
        rw [here] at good prior ran
        obtain ⟨_, moved, _, less⟩ := advance ok good
        rw [moved] at ran
        cases ran
        omega
  have := (bound (work graph (states 0) + 1)).2
  omega

theorem execute_complete (ok : certify graph = true) : execute graph = true := by
  have loop (fuel : Nat) (s : Stack) (good : invariant graph s)
      (bound : work graph s ≤ fuel) : run graph fuel s = true := by
    induction fuel generalizing s with
    | zero =>
      cases s with
      | nil => rfl
      | cons f fs =>
        simp only [work] at bound
        omega
    | succ fuel ih =>
      cases s with
      | nil => rfl
      | cons f fs =>
        obtain ⟨after, ran, validAfter, less⟩ := advance ok good
        rw [run, ran]
        exact ih after validAfter (by omega)
  simp [execute, ok, loop _ _ (initial ok) (Nat.le_refl _)]

#print axioms progress
#print axioms terminates
#print axioms execute_complete

end Omega.Synchronization.Psi.Portable
