import Init.Prelude

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Prelude.lean#L388-L389
universe u

theorem OmegaProofs.eqTrans {α : Sort u} {x y z : α} (xy : x = y) (yz : y = z) : x = z :=
  Eq.trans xy yz

-- Recheck the upstream proof body at the full universe-polymorphic type.
example {α : Sort u} {x y z : α} (xy : x = y) (yz : y = z) : x = z := yz ▸ xy

theorem OmegaProofs.eqTransBool (x y z : Bool) (xy : x = y) (yz : y = z) : x = z :=
  Eq.trans xy yz

-- Both premises hold at this input; the false twin asks for x ≠ z.
example : ¬ (∀ x y z : Bool, x = y → y = z → x ≠ z) := fun h => h false false false rfl rfl rfl

#print axioms OmegaProofs.eqTrans
#print axioms OmegaProofs.eqTransBool
