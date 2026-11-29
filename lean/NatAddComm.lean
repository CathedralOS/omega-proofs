import Init.Data.Nat.Basic

theorem OmegaProofs.natAddComm (a b : Nat) : a + b = b + a :=
  Nat.add_comm a b

example : (1 : Nat) + 0 ≠ 0 := by decide

#print axioms OmegaProofs.natAddComm
