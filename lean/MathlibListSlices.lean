import Mathlib.Data.List.TakeDrop

namespace OmegaProofs

variable {α : Type u}

theorem dropTakeAppendDrop (xs : List α) (m n : Nat) :
    (xs.drop m).take n ++ xs.drop (m + n) = xs.drop m := List.drop_take_append_drop xs m n

theorem tailDropComm (xs : List α) (n : Nat) :
    (xs.drop n).tail = xs.tail.drop n := List.tail_drop_eq_drop_tail xs n

example : (([1, 2, 3] : List Nat).drop 1).take 1 ++ [1, 2, 3].drop (1 + 1) ≠ [1, 2, 3] := by decide
example : (([1, 2] : List Nat).drop 0).tail ≠ [1, 2].drop 0 := by decide

end OmegaProofs

#print axioms OmegaProofs.dropTakeAppendDrop
#print axioms OmegaProofs.tailDropComm
