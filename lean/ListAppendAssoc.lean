import Init.Data.List.Basic

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Basic.lean#L627-L630
theorem OmegaProofs.listAppendAssoc {α : Type u} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) :=
  List.append_assoc xs ys zs

theorem OmegaProofs.listAppendAssocType {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) :=
  List.append_assoc xs ys zs

example : ((([] : List Bool) ++ [true]) ++ [false]) ≠ [] ++ ([false] ++ [true]) := by decide

#print axioms OmegaProofs.listAppendAssoc
#print axioms OmegaProofs.listAppendAssocType
