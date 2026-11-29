import Mathlib.Data.List.Intervals

namespace OmegaProofs

-- The Omega definitions use predecessor subtraction and the default range step of one.
private def subtract : Nat → Nat → Nat
  | m, 0 => m
  | m, n + 1 => subtract m.pred n

private theorem subtract_eq (m n : Nat) : subtract m n = m - n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => cases m <;> simp [subtract, ih, Nat.succ_sub_succ]

private def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: rangeFrom (start + 1) n

private theorem rangeFrom_eq (start n : Nat) : rangeFrom start n = List.range' start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [rangeFrom, List.range'_succ, ih]

example (n m : Nat) : rangeFrom n (subtract m n) = List.Ico n m := by
  rw [rangeFrom_eq, subtract_eq, List.Ico]

theorem intervalLength (n m : Nat) : (List.Ico n m).length = m - n := List.Ico.length n m

theorem intervalSelfEmpty (n : Nat) : List.Ico n n = [] := List.Ico.self_empty

theorem intervalSuccSingleton (n : Nat) : List.Ico n (n + 1) = [n] := List.Ico.succ_singleton

example : (List.Ico 3 5).length ≠ 5 := by decide
example : List.Ico 2 2 ≠ [2] := by decide
example : List.Ico 2 3 ≠ [3] := by decide

end OmegaProofs

#print axioms OmegaProofs.intervalLength
#print axioms OmegaProofs.intervalSelfEmpty
#print axioms OmegaProofs.intervalSuccSingleton
