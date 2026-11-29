import Init.Data.Nat.Lemmas

theorem OmegaProofs.natMulAdd (a b c : Nat) : a * (b + c) = a * b + a * c :=
  Nat.mul_add a b c

example : (2 : Nat) * (0 + 1) ≠ 2 * 0 + 1 := by decide

theorem OmegaProofs.natMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) :=
  Nat.mul_assoc a b c

example : ((2 : Nat) * 3) * 0 ≠ 2 * 3 := by decide

#print axioms OmegaProofs.natMulAdd
#print axioms OmegaProofs.natMulAssoc

theorem OmegaProofs.natMulZero (a : Nat) : a * 0 = 0 := Nat.mul_zero a
theorem OmegaProofs.natMulSucc (a b : Nat) : a * (b + 1) = a * b + a := Nat.mul_succ a b
theorem OmegaProofs.natZeroMul (b : Nat) : 0 * b = 0 := Nat.zero_mul b
theorem OmegaProofs.natOneMul (b : Nat) : 1 * b = b := Nat.one_mul b
theorem OmegaProofs.natMulOne (a : Nat) : a * 1 = a := Nat.mul_one a

#print axioms OmegaProofs.natMulZero
#print axioms OmegaProofs.natMulSucc
#print axioms OmegaProofs.natZeroMul
#print axioms OmegaProofs.natOneMul
#print axioms OmegaProofs.natMulOne

theorem OmegaProofs.natMulTwo (a : Nat) : a * 2 = a + a := Nat.mul_two a
#print axioms OmegaProofs.natMulTwo

theorem OmegaProofs.natSuccMul (a b : Nat) : a.succ * b = a * b + b := Nat.succ_mul a b
theorem OmegaProofs.natMulComm (a b : Nat) : a * b = b * a := Nat.mul_comm a b
theorem OmegaProofs.natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := Nat.add_mul a b c
theorem OmegaProofs.natTwoMul (a : Nat) : 2 * a = a + a := Nat.two_mul a
theorem OmegaProofs.natMulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) :=
  Nat.mul_left_comm a b c
theorem OmegaProofs.natMulRightComm (a b c : Nat) : (a * b) * c = (a * c) * b :=
  Nat.mul_right_comm a b c
theorem OmegaProofs.natMulMulMulComm (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) :=
  Nat.mul_mul_mul_comm a b c d

#print axioms OmegaProofs.natSuccMul
#print axioms OmegaProofs.natMulComm
#print axioms OmegaProofs.natAddMul
#print axioms OmegaProofs.natTwoMul
#print axioms OmegaProofs.natMulLeftComm
#print axioms OmegaProofs.natMulRightComm
#print axioms OmegaProofs.natMulMulMulComm
