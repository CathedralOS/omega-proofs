import Mathlib.Data.Nat.Dist

namespace OmegaProofs.MathlibNatDistance

theorem distComm (n m : Nat) : Nat.dist n m = Nat.dist m n := Nat.dist_comm n m

theorem distSelf (n : Nat) : Nat.dist n n = 0 := Nat.dist_self n

theorem distEqZero {n m : Nat} (h : n = m) : Nat.dist n m = 0 := Nat.dist_eq_zero h

theorem distEqSubOfLe {n m : Nat} (h : n ≤ m) : Nat.dist n m = m - n :=
  Nat.dist_eq_sub_of_le h

theorem distEqSubOfLeRight {n m : Nat} (h : m ≤ n) : Nat.dist n m = n - m :=
  Nat.dist_eq_sub_of_le_right h

-- Omega expresses each order hypothesis as zero truncated subtraction.
example (n m : Nat) : n - m = 0 ↔ n ≤ m := Nat.sub_eq_zero_iff_le
example {n m : Nat} (h : n - m = 0) : Nat.dist n m = m - n :=
  distEqSubOfLe (Nat.sub_eq_zero_iff_le.mp h)
example {n m : Nat} (h : m - n = 0) : Nat.dist n m = n - m :=
  distEqSubOfLeRight (Nat.sub_eq_zero_iff_le.mp h)

theorem distZeroRight (n : Nat) : Nat.dist n 0 = n := Nat.dist_zero_right n

theorem distZeroLeft (n : Nat) : Nat.dist 0 n = n := Nat.dist_zero_left n

theorem distAddAddRight (n k m : Nat) : Nat.dist (n + k) (m + k) = Nat.dist n m :=
  Nat.dist_add_add_right n k m

theorem distAddAddLeft (k n m : Nat) : Nat.dist (k + n) (k + m) = Nat.dist n m :=
  Nat.dist_add_add_left k n m

theorem distEqIntro {n m k l : Nat} (h : n + m = k + l) : Nat.dist n k = Nat.dist l m :=
  Nat.dist_eq_intro h

theorem distSuccSucc {i j : Nat} : Nat.dist i.succ j.succ = Nat.dist i j := Nat.dist_succ_succ

#print axioms distComm
#print axioms distSelf
#print axioms distEqZero
#print axioms distEqSubOfLe
#print axioms distEqSubOfLeRight
#print axioms distZeroRight
#print axioms distZeroLeft
#print axioms distAddAddRight
#print axioms distAddAddLeft
#print axioms distEqIntro
#print axioms distSuccSucc

end OmegaProofs.MathlibNatDistance
