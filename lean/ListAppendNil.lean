import Init.Data.List.Basic

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Basic.lean#L612-L616
theorem OmegaProofs.listAppendNil {α : Type u} (xs : List α) :
    xs ++ [] = xs :=
  List.append_nil xs

theorem OmegaProofs.listAppendNilType {α : Type} (xs : List α) :
    xs ++ [] = xs :=
  List.append_nil xs

example : ([true] : List Bool) ++ [true] ≠ [true] := by decide

#print axioms OmegaProofs.listAppendNil
#print axioms OmegaProofs.listAppendNilType
