import Mathlib.Data.Nat.Dist

namespace OmegaProofs.MathlibNatDistanceBounds

theorem distTriLeft (n m : Nat) : m ≤ Nat.dist n m + n := Nat.dist_tri_left n m
theorem distTriRight (n m : Nat) : m ≤ n + Nat.dist n m := Nat.dist_tri_right n m
theorem distTriLeftPrime (n m : Nat) : n ≤ Nat.dist n m + m := Nat.dist_tri_left' n m
theorem distTriRightPrime (n m : Nat) : n ≤ m + Nat.dist n m := Nat.dist_tri_right' n m

theorem eqOfDistEqZero {n m : Nat} (h : Nat.dist n m = 0) : n = m := Nat.eq_of_dist_eq_zero h

theorem triangleInequality (n m k : Nat) : Nat.dist n k ≤ Nat.dist n m + Nat.dist m k :=
  Nat.dist.triangle_inequality n m k

-- Every Omega order conclusion is expressed with the same truncated subtraction.
example (n m : Nat) : n - m = 0 ↔ n ≤ m := Nat.sub_eq_zero_iff_le
example (n m k : Nat) : Nat.dist n k - (Nat.dist n m + Nat.dist m k) = 0 :=
  Nat.sub_eq_zero_iff_le.mpr (triangleInequality n m k)

#print axioms distTriLeft
#print axioms distTriRight
#print axioms distTriLeftPrime
#print axioms distTriRightPrime
#print axioms eqOfDistEqZero
#print axioms triangleInequality

end OmegaProofs.MathlibNatDistanceBounds
