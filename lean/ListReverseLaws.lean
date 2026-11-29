import Init.Data.List.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Basic.lean#L569
theorem OmegaProofs.listReverseNil {α : Type u} : ([] : List α).reverse = [] :=
  List.reverse_nil

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Lemmas.lean#L2596-L2597
theorem OmegaProofs.listReverseSingleton {α : Type u} (a : α) : [a].reverse = [a] :=
  List.reverse_singleton

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Basic.lean#L647-L653
theorem OmegaProofs.listReverseAuxEqAppend {α : Type u} (xs ys : List α) :
    List.reverseAux xs ys = List.reverseAux xs [] ++ ys :=
  List.reverseAux_eq_append

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Basic.lean#L655-L657
theorem OmegaProofs.listReverseCons {α : Type u} (a : α) (xs : List α) :
    (a :: xs).reverse = xs.reverse ++ [a] :=
  List.reverse_cons

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Lemmas.lean#L2554-L2555
theorem OmegaProofs.listReverseConcat {α : Type u} (xs : List α) (a : α) :
    (xs ++ [a]).reverse = a :: xs.reverse :=
  List.reverse_concat

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/List/Lemmas.lean#L2478-L2481
theorem OmegaProofs.listReverseAuxReverseAuxNil {α : Type u} (xs ys : List α) :
    List.reverseAux (List.reverseAux xs ys) [] = List.reverseAux ys xs :=
  List.reverseAux_reverseAux_nil

example : ([] : List Bool).reverse ≠ [true] := by decide
example : [true].reverse ≠ [true, true] := by decide
example : (true :: [false]).reverse ≠ true :: [false].reverse := by decide
example : ([true, false] ++ [false]).reverse ≠ false :: [true, false] := by decide
example : List.reverseAux (List.reverseAux [true] [false]) [] ≠ List.reverseAux [true] [false] := by decide

#print axioms OmegaProofs.listReverseNil
#print axioms OmegaProofs.listReverseSingleton
#print axioms OmegaProofs.listReverseAuxEqAppend
#print axioms OmegaProofs.listReverseCons
#print axioms OmegaProofs.listReverseConcat
#print axioms OmegaProofs.listReverseAuxReverseAuxNil
