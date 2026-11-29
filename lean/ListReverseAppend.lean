import Init.Data.List.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Lemmas.lean#L2540-L2541
theorem OmegaProofs.listReverseAppend {α : Type u} (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse :=
  List.reverse_append

theorem OmegaProofs.listReverseAppendType {α : Type} (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse :=
  List.reverse_append

example : (([true] : List Bool) ++ [false]).reverse ≠ [true].reverse ++ [false].reverse := by decide

#print axioms OmegaProofs.listReverseAppend
#print axioms OmegaProofs.listReverseAppendType
