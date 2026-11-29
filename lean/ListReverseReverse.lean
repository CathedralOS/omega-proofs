import Init.Data.List.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Lemmas.lean#L2478-L2485
theorem OmegaProofs.listReverseReverse {α : Type u} (xs : List α) :
    xs.reverse.reverse = xs :=
  List.reverse_reverse xs

theorem OmegaProofs.listReverseReverseUInt64 (xs : List UInt64) :
    xs.reverse.reverse = xs :=
  List.reverse_reverse xs

example : ([0, 1] : List UInt64).reverse ≠ [0, 1] := by decide

#print axioms OmegaProofs.listReverseReverse
#print axioms OmegaProofs.listReverseReverseUInt64
