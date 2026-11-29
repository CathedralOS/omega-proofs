import Mathlib.Data.List.Basic

-- https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Basic.lean#L213-L214
theorem OmegaProofs.mathlibListReplicateAdd {α : Type u} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a :=
  List.replicate_add m n a

theorem OmegaProofs.mathlibListReplicateAddType {α : Type} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a :=
  List.replicate_add m n a

example : List.replicate (0 + 1) true ≠ List.replicate 0 true ++ List.replicate 0 true := by decide

#print axioms OmegaProofs.mathlibListReplicateAdd
#print axioms OmegaProofs.mathlibListReplicateAddType
