import Init.Data.Nat.Lemmas

namespace OmegaProofs

theorem natPredZero : Nat.pred 0 = 0 := Nat.pred_zero
#print axioms natPredZero

theorem natPredSucc (n : Nat) : Nat.pred n.succ = n := Nat.pred_succ n
#print axioms natPredSucc

theorem natSubZero (n : Nat) : n - 0 = n := Nat.sub_zero n
#print axioms natSubZero

theorem natSubSucc (n m : Nat) : n - m.succ = Nat.pred (n - m) := Nat.sub_succ n m
#print axioms natSubSucc

theorem natSubOne (n : Nat) : n - 1 = Nat.pred n := Nat.sub_one n
#print axioms natSubOne

theorem natPredEqSubOne (n : Nat) : Nat.pred n = n - 1 := Nat.pred_eq_sub_one
#print axioms natPredEqSubOne

theorem natZeroSubOne : (0 : Nat) - 1 = 0 := Nat.zero_sub_one
#print axioms natZeroSubOne

theorem natAddOneSubOne (n : Nat) : n + 1 - 1 = n := Nat.add_one_sub_one n
#print axioms natAddOneSubOne

theorem natSuccSubSucc (n m : Nat) : n.succ - m.succ = n - m := Nat.succ_sub_succ n m
#print axioms natSuccSubSucc

theorem natZeroSub (n : Nat) : 0 - n = 0 := Nat.zero_sub n
#print axioms natZeroSub

theorem natSubSelf (n : Nat) : n - n = 0 := Nat.sub_self n
#print axioms natSubSelf

theorem natSubAddEq (a b c : Nat) : a - (b + c) = a - b - c := Nat.sub_add_eq a b c
#print axioms natSubAddEq

theorem natSubSub (n m k : Nat) : n - m - k = n - (m + k) := Nat.sub_sub n m k
#print axioms natSubSub

theorem natAddSubCancel (n m : Nat) : n + m - m = n := Nat.add_sub_cancel n m
#print axioms natAddSubCancel

theorem natAddSubCancelRight (a b : Nat) : a + b - b = a := Nat.add_sub_cancel_right a b
#print axioms natAddSubCancelRight

theorem natAddSubCancelLeft (n m : Nat) : n + m - n = m := Nat.add_sub_cancel_left n m
#print axioms natAddSubCancelLeft

theorem natSubSuccPrime (m n : Nat) : m - n.succ = m - n - 1 := Nat.sub_succ' m n
#print axioms natSubSuccPrime

-- Each false control replaces the correct result with its successor.
example (n : Nat) : n ≠ n.succ := Nat.ne_of_lt (Nat.lt_succ_self n)

end OmegaProofs
