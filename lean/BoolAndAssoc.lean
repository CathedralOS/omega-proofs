import Init.SimpLemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/SimpLemmas.lean#L385-L386
theorem OmegaProofs.boolAndAssoc (x y z : Bool) : ((x && y) && z) = (x && (y && z)) :=
  Bool.and_assoc x y z

example (x y z : Bool) : ((x && y) && z) = (x && (y && z)) := by
  cases x <;> cases y <;> cases z <;> decide

-- Changing only the inner right-hand operator to OR fails at (true, false, true).
example : ((true && false) && true) ≠ (true && (false || true)) := by decide

#print axioms OmegaProofs.boolAndAssoc
