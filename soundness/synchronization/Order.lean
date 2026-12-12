import Workers

namespace Omega.Synchronization.Order

-- Slot zero is reserved. The sixteen-bit rank can come from any source,
-- including an unverified computation of transitive closure.
abbrev Mask := BitVec 16
structure Graph where
  edges : Nat → Mask
  rank : Nat → Mask

def bit (i : Nat) : Mask := (1 : Mask) <<< i

def targets (g : Graph) (row rank : Mask) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let valid := (row &&& bit (i + 1)) == 0 || decide ((g.rank (i + 1)).toNat < rank.toNat)
    valid && targets g row rank i

def rows (g : Graph) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let row := g.edges (i + 1)
    let valid := row == 0 || ((row &&& 1) == 0 && targets g row (g.rank (i + 1)) 15)
    valid && rows g i

def closed (g : Graph) : Bool := g.edges 0 == 0 && rows g 15

def indexed (g : Graph) (x y : Nat) : Bool :=
  decide (0 < x) && decide (x ≤ 15) && decide (0 < y) && decide (y ≤ 15) &&
    (g.edges x &&& bit y) != 0

private theorem counted {test : Nat → Bool} {scan : Nat → Bool}
    (step : ∀ n, scan (n + 1) = (test (n + 1) && scan n))
    {i n : Nat} (positive : 0 < i) (within : i ≤ n) (ok : scan n = true) :
    test i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge within positive)
  | succ n ih =>
    rw [step, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le within with rfl | smaller
    · exact ok.1
    · exact ih (Nat.le_of_lt_succ smaller) ok.2

theorem strict_descent {g : Graph} (accepted : closed g = true)
    {x y : Nat} (edge : indexed g x y = true) :
    (g.rank y).toNat < (g.rank x).toNat := by
  simp only [indexed, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at edge
  obtain ⟨⟨⟨⟨hx, xlim⟩, hy⟩, ylim⟩, present⟩ := edge
  have row := counted (test := fun i => g.edges i == 0 ||
    ((g.edges i &&& 1) == 0 && targets g (g.edges i) (g.rank i) 15))
    (scan := rows g) (fun _ => rfl) hx xlim (Bool.and_eq_true _ _ |>.mp accepted).2
  have nonempty : g.edges x ≠ 0 := by
    intro empty
    simp [empty] at present
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at row
  have column := counted (test := fun i => (g.edges x &&& bit i) == 0 ||
    decide ((g.rank i).toNat < (g.rank x).toNat)) (scan := targets g (g.edges x) (g.rank x))
    (fun _ => rfl) hy ylim (row.resolve_left nonempty).2
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at column
  exact column.resolve_left present

-- Every edge required by a worker is represented. Here the table may
-- contain extra edges, and ranks need not be contiguous or distinct.
private theorem rank_valid {g : Graph} (ordered : closed g = true)
    (held sent : List Nat) (code : Workers.Code)
    (checked : Workers.verify (indexed g) held sent code = true) :
    Workers.verify (Workers.descending (fun x => (g.rank x).toNat)) held sent code = true := by
  induction code generalizing held sent <;>
    simp only [Workers.verify, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      Workers.descending, decide_eq_true_eq] at checked ⊢
  case done => exact checked
  case acquire lock next ih =>
    exact ⟨fun x member => strict_descent ordered (checked.1 x member), ih _ _ checked.2⟩
  case release lock next ih => exact ⟨checked.1, ih _ _ checked.2⟩
  case attempt lock yes no yesIH noIH =>
    exact ⟨checked.1.imp_right (yesIH _ _), noIH _ _ checked.2⟩
  case branch left right l r => exact ⟨l _ _ checked.1, r _ _ checked.2⟩
  case publish signal next ih => exact ih _ _ checked
  case wait signal next ih => exact ⟨checked.1, ih _ _ checked.2⟩

theorem deadlock_free {n : Nat} {program : Fin n → Workers.Code} {state : Workers.State n}
    {g : Graph} (ordered : closed g = true)
    (coverage : Workers.checkEdges (indexed g) program = true)
    (path : Workers.Reaches program state) (group : Fin n → Prop)
    (blocked : ∀ worker, group worker → Workers.Blocked state group worker) :
    ∀ worker, ¬ group worker := by
  refine Workers.deadlock_free (rank := fun x => (g.rank x).toNat) ?_ path group blocked
  exact List.all_eq_true.mpr (fun i member => rank_valid ordered [] [] (program i)
    (List.all_eq_true.mp coverage i member))

private def sample (forward back : Mask) : Graph where
  edges := fun i => if i = 1 then forward else if i = 15 then back else 0
  rank := fun i => if i = 1 then 32768 else 0

example : closed (sample 32768 0) = true := by decide
example : closed (sample 32768 2) = false := by decide
example : closed (sample 1 0) = false := by decide
example : closed (sample 2 0) = false := by decide

end Omega.Synchronization.Order

#print axioms Omega.Synchronization.Order.strict_descent
#print axioms Omega.Synchronization.Order.deadlock_free
