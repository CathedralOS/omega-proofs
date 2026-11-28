import Init.Data.Bool

-- Lean proves this theorem with `by decide` at the pinned revision.
-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Bool.lean#L98
theorem OmegaProofs.boolAndComm (x y : Bool) : (x && y) = (y && x) :=
  Bool.and_comm x y

-- Rebuild the upstream proof body as well as checking the imported declaration.
example : ∀ (x y : Bool), (x && y) = (y && x) := by decide

-- Counterexample to the changed Omega goal at x = true, y = false.
example : (true && false) ≠ (false || true) := by decide

#print axioms OmegaProofs.boolAndComm
