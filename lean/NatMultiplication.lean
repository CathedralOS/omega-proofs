import Init.Data.Nat.Basic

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
