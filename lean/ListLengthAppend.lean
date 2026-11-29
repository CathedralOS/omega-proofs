import Init.Data.List.Basic

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Basic.lean#L622-L625
theorem OmegaProofs.listLengthAppend {α : Type u} {xs ys : List α} :
    (xs ++ ys).length = xs.length + ys.length :=
  List.length_append

theorem OmegaProofs.listLengthAppendType {α : Type} {xs ys : List α} :
    (xs ++ ys).length = xs.length + ys.length :=
  List.length_append

theorem OmegaProofs.listLengthAppendBool {xs ys : List Bool} :
    (xs ++ ys).length = xs.length + ys.length :=
  List.length_append

example : (([] : List Bool) ++ []).length ≠ Nat.succ (0 + 0) := by decide

#print axioms OmegaProofs.listLengthAppend
#print axioms OmegaProofs.listLengthAppendType
#print axioms OmegaProofs.listLengthAppendBool
