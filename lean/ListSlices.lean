import Init.Data.List.Nat.TakeDrop

namespace OmegaProofs

variable {α : Type u}

private def dropCount (n : Nat) (xs : List α) : List α :=
  match n with
  | 0 => xs
  | n + 1 => dropCount n xs.tail

example (n : Nat) (xs : List α) : dropCount n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [dropCount, ih]

private def plus : Nat → Nat → Nat
  | 0, n => n
  | m + 1, n => (plus m n).succ

example (m n : Nat) : plus m n = m + n := by
  induction m with
  | zero => simp [plus]
  | succ m ih => simp [plus, ih, Nat.succ_add]

theorem dropDrop (i j : Nat) (xs : List α) : (xs.drop j).drop i = xs.drop (j + i) := List.drop_drop

theorem takeAppendDrop (i : Nat) (xs : List α) : xs.take i ++ xs.drop i = xs := List.take_append_drop i xs

theorem takeAppendLength (xs ys : List α) : (xs ++ ys).take xs.length = xs := List.take_append_length

theorem dropAppendLength (xs ys : List α) : (xs ++ ys).drop xs.length = ys := List.drop_append_length

theorem dropLengthAddAppend (xs ys : List α) (i : Nat) :
    (xs ++ ys).drop (xs.length + i) = ys.drop i := List.drop_length_add_append i

theorem tailDrop (xs : List α) (i : Nat) : (xs.drop i).tail = xs.drop (i + 1) := List.tail_drop

example : (([1, 2, 3] : List Nat).drop 1).drop 1 ≠ [1, 2, 3].drop 1 := by decide
example : ([1, 2] : List Nat).take 1 ++ [1, 2].drop 1 ≠ [1, 2].drop 1 := by decide
example : (([1] : List Nat) ++ [2]).take 1 ≠ [2] := by decide
example : (([1] : List Nat) ++ [2]).drop 1 ≠ [1] := by decide
example : (([1] : List Nat) ++ [2, 3]).drop (1 + 1) ≠ [2, 3] := by decide
example : (([1, 2] : List Nat).drop 0).tail ≠ [1, 2].drop 0 := by decide

end OmegaProofs

#print axioms OmegaProofs.dropDrop
#print axioms OmegaProofs.takeAppendDrop
#print axioms OmegaProofs.takeAppendLength
#print axioms OmegaProofs.dropAppendLength
#print axioms OmegaProofs.dropLengthAddAppend
#print axioms OmegaProofs.tailDrop
