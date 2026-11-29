import Init.Data.List.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Lemmas.lean#L2431-L2434
theorem OmegaProofs.listLengthReverse {α : Type u} (xs : List α) :
    xs.reverse.length = xs.length :=
  List.length_reverse

theorem OmegaProofs.listLengthReverseType {α : Type} (xs : List α) :
    xs.reverse.length = xs.length :=
  List.length_reverse

example : ([] : List Bool).reverse.length ≠ Nat.succ ([] : List Bool).length := by decide

#print axioms OmegaProofs.listLengthReverse
#print axioms OmegaProofs.listLengthReverseType
