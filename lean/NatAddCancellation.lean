import Init.Data.Nat.Lemmas

namespace OmegaProofs

theorem addZero (n : Nat) : n + 0 = n := Nat.add_zero n

theorem addOne (n : Nat) : n + 1 = n.succ := Nat.add_one n

theorem addSucc (n m : Nat) : n + m.succ = (n + m).succ := Nat.add_succ n m

theorem oneAdd (n : Nat) : 1 + n = n.succ := Nat.one_add n

theorem oneAddSubOne (n : Nat) : (1 + n) - 1 = n := Nat.one_add_sub_one n

theorem addLeftCancel {k a b : Nat} (h : k + a = k + b) : a = b := Nat.add_left_cancel h

theorem addRightCancel {k a b : Nat} (h : a + k = b + k) : a = b := Nat.add_right_cancel h

theorem addLeftCancelIff {k a b : Nat} : k + a = k + b ↔ a = b := Nat.add_left_cancel_iff

theorem addRightCancelIff {k a b : Nat} : a + k = b + k ↔ a = b := Nat.add_right_cancel_iff

end OmegaProofs

#print axioms OmegaProofs.addZero
#print axioms OmegaProofs.addOne
#print axioms OmegaProofs.addSucc
#print axioms OmegaProofs.oneAdd
#print axioms OmegaProofs.oneAddSubOne
#print axioms OmegaProofs.addLeftCancel
#print axioms OmegaProofs.addRightCancel
#print axioms OmegaProofs.addLeftCancelIff
#print axioms OmegaProofs.addRightCancelIff
