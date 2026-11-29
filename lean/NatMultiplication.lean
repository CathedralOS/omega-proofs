import Init.Data.Nat.Basic

theorem OmegaProofs.natMulAdd (a b c : Nat) : a * (b + c) = a * b + a * c :=
  Nat.mul_add a b c

example : (2 : Nat) * (0 + 1) ≠ 2 * 0 + 1 := by decide

theorem OmegaProofs.natMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) :=
  Nat.mul_assoc a b c

example : ((2 : Nat) * 3) * 0 ≠ 2 * 3 := by decide

#print axioms OmegaProofs.natMulAdd
#print axioms OmegaProofs.natMulAssoc
