import Init.Prelude

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Prelude.lean#L372-L373
universe u

theorem OmegaProofs.eqSymm {α : Sort u} {x y : α} (h : x = y) : y = x :=
  Eq.symm h

theorem OmegaProofs.eqSymmBool (x y : Bool) (h : x = y) : y = x :=
  Eq.symm h

-- Equal inputs refute the disequality conclusion. Distinct inputs refute
-- unconditional equality when the hypothesis is removed.
example : ¬ (∀ x y : Bool, x = y → y ≠ x) := fun h => h false false rfl rfl
example : ¬ (∀ x y : Bool, y = x) := fun h => Bool.noConfusion (h false true)

#print axioms OmegaProofs.eqSymm
#print axioms OmegaProofs.eqSymmBool
