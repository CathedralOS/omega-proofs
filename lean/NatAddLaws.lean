import Init.Data.Nat.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Nat/Basic.lean#L131-L140
theorem OmegaProofs.natZeroAdd (b : Nat) : 0 + b = b := Nat.zero_add b
theorem OmegaProofs.natSuccAdd (a b : Nat) : a.succ + b = (a + b).succ := Nat.succ_add a b

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Nat/Basic.lean#L162-L171
theorem OmegaProofs.natAddAssoc (a b c : Nat) : (a + b) + c = a + (b + c) :=
  Nat.add_assoc a b c

theorem OmegaProofs.natAddLeftComm (a b c : Nat) : a + (b + c) = b + (a + c) :=
  Nat.add_left_comm a b c

theorem OmegaProofs.natAddRightComm (a b c : Nat) : (a + b) + c = (a + c) + b :=
  Nat.add_right_comm a b c

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Nat/Lemmas.lean#L195-L196
theorem OmegaProofs.natAddAddAddComm (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) :=
  Nat.add_add_add_comm a b c d

#print axioms OmegaProofs.natZeroAdd
#print axioms OmegaProofs.natSuccAdd
#print axioms OmegaProofs.natAddAssoc
#print axioms OmegaProofs.natAddLeftComm
#print axioms OmegaProofs.natAddRightComm
#print axioms OmegaProofs.natAddAddAddComm
