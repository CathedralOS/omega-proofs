import Mathlib.Data.Nat.Dist

namespace OmegaProofs.MathlibNatDistanceScale

theorem distEquation (n m : Nat) : Nat.dist n m = (n - m) + (m - n) := Nat.dist.eq_1 n m

theorem distMulRight (n k m : Nat) : Nat.dist (n * k) (m * k) = Nat.dist n m * k :=
  Nat.dist_mul_right n k m

theorem distMulLeft (k n m : Nat) : Nat.dist (k * n) (k * m) = k * Nat.dist n m :=
  Nat.dist_mul_left k n m

theorem distEqMaxSubMin {i j : Nat} : Nat.dist i j = max i j - min i j := Nat.dist_eq_max_sub_min

theorem distPosOfNe {i j : Nat} (h : i ≠ j) : 0 < Nat.dist i j := Nat.dist_pos_of_ne h

-- Compare the source recurrences to Lean's min, max and propositional inequality.
private def maximum : Nat → Nat → Nat
  | 0, m => m
  | n+1, m => (maximum n m.pred).succ

private def minimum : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, m+1 => (minimum n m).succ

private def equalMark : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 | _+1, 0 => 0
  | n+1, m+1 => equalMark n m

private theorem maximum_eq (n m : Nat) : maximum n m = max n m := by
  induction n generalizing m with
  | zero => simp [maximum]
  | succ n ih => cases m <;> simp [maximum, ih, Nat.succ_max_succ]

private theorem minimum_eq (n m : Nat) : minimum n m = min n m := by
  induction n generalizing m with
  | zero => simp [minimum]
  | succ n ih => cases m <;> simp [minimum, ih, Nat.succ_min_succ]

private theorem equalMark_zero (n m : Nat) : equalMark n m = 0 ↔ n ≠ m := by
  induction n generalizing m with
  | zero => cases m <;> simp [equalMark]
  | succ n ih => cases m <;> simp [equalMark, ih]

example (i j : Nat) : Nat.dist i j = maximum i j - minimum i j := by
  simpa only [maximum_eq, minimum_eq] using (distEqMaxSubMin (i := i) (j := j))

example (d : Nat) : 1 - d = 0 ↔ 0 < d := Nat.sub_eq_zero_iff_le
example {i j : Nat} (h : equalMark i j = 0) : 1 - Nat.dist i j = 0 :=
  Nat.sub_eq_zero_iff_le.mpr (distPosOfNe ((equalMark_zero i j).mp h))

example : ¬ 2 ≤ Nat.dist 1 0 := by decide

#print axioms distEquation
#print axioms distMulRight
#print axioms distMulLeft
#print axioms distEqMaxSubMin
#print axioms distPosOfNe

end OmegaProofs.MathlibNatDistanceScale
