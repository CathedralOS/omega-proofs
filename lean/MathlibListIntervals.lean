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

-- These are the forms of ≤ and < used by the Omega contracts.
example (n m : Nat) : m ≤ n ↔ subtract m n = 0 := by rw [subtract_eq, Nat.sub_eq_zero_iff_le]
example (n m : Nat) : n < m ↔ subtract m n = Nat.succ (subtract m (n + 1)) := by
  simp only [subtract_eq]; omega
example (m : Nat) : 0 < m ↔ m.pred.succ = m := by cases m <;> simp
example (m : Nat) : m.pred = m - 1 := by cases m <;> rfl

-- The Omega addition recurses on its first input. The gaps range over all of Nat.
private def plus : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d => (plus n d).succ

private theorem plus_eq (n d : Nat) : plus n d = n + d := by
  induction n with
  | zero => simp [plus]
  | succ n ih => simp [plus, ih, Nat.succ_add]

example (n m : Nat) : n ≤ m ↔ ∃ d, m = plus n d := by
  simp only [plus_eq]
  constructor
  · intro h; exact ⟨m - n, by omega⟩
  · rintro ⟨d, hd⟩; omega

private def append : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: append xs ys

example (xs ys : List Nat) : append xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append, ih]

theorem intervalNilOfLe {n m : Nat} (h : m ≤ n) : List.Ico n m = [] := List.Ico.eq_nil_of_le h

theorem intervalEmptyIff {n m : Nat} : List.Ico n m = [] ↔ m ≤ n := List.Ico.eq_empty_iff

theorem intervalCons {n m : Nat} (h : n < m) :
    List.Ico n m = n :: List.Ico (n + 1) m := List.Ico.eq_cons h

theorem intervalPredSingleton {m : Nat} (h : 0 < m) :
    List.Ico (m - 1) m = [m - 1] := List.Ico.pred_singleton h

theorem intervalAppend {n m l : Nat} (hnm : n ≤ m) (hml : m ≤ l) :
    List.Ico n m ++ List.Ico m l = List.Ico n l := List.Ico.append_consecutive hnm hml

theorem intervalSuccTop {n m : Nat} (h : n ≤ m) :
    List.Ico n (m + 1) = List.Ico n m ++ [m] := List.Ico.succ_top h

-- Omitting either bound in the append theorem changes the list.
example : List.Ico 2 1 ++ List.Ico 1 3 ≠ List.Ico 2 3 := by decide
example : List.Ico 0 2 ++ List.Ico 2 1 ≠ List.Ico 0 1 := by decide
example : List.Ico 1 2 ++ List.Ico 2 4 ≠ List.Ico 1 2 := by decide
example : List.Ico 3 2 ≠ List.Ico 3 1 ++ [1] := by decide
example : List.Ico 1 3 ≠ List.Ico 1 2 ++ [1] := by decide
example : List.Ico 2 5 ≠ [] := by decide
example : List.Ico 2 2 ≠ 2 :: List.Ico 3 2 := by decide
example : List.Ico 2 4 ≠ 4 :: List.Ico 3 4 := by decide
example : List.Ico (0 - 1) 0 ≠ [0 - 1] := by decide
example : List.Ico (2 - 1) 2 ≠ [2] := by decide

-- Shift every element by the same offsets, preserving the list order.
private def shift (add remove : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => subtract (plus add x) remove :: shift add remove xs

private theorem shift_eq (add remove : Nat) (xs : List Nat) :
    shift add remove xs = xs.map (fun x => add + x - remove) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [shift, subtract_eq, plus_eq, ih]

example (k : Nat) (xs : List Nat) : shift k 0 xs = xs.map (k + ·) := by simp [shift_eq]
example (k : Nat) (xs : List Nat) : shift 0 k xs = xs.map (· - k) := by simp [shift_eq]

example (n : Nat) : rangeFrom 0 n = List.range n := by rw [rangeFrom_eq, List.range_eq_range']

theorem intervalZeroBot (n : Nat) : List.Ico 0 n = List.range n := List.Ico.zero_bot n

theorem intervalMapAdd (n m k : Nat) :
    (List.Ico n m).map (k + ·) = List.Ico (n + k) (m + k) := List.Ico.map_add n m k

theorem intervalMapSub (n m k : Nat) (h : k ≤ n) :
    (List.Ico n m).map (· - k) = List.Ico (n - k) (m - k) := List.Ico.map_sub n m k h

-- The two maps compose back to the original interval, including reversed endpoints.
example (n m k : Nat) : ((List.Ico n m).map (k + ·)).map (· - k) = List.Ico n m := by
  rw [intervalMapAdd, intervalMapSub _ _ _ (by omega)]
  simp

example : List.Ico 0 2 ≠ List.range 3 := by decide
example : List.Ico 0 2 ≠ List.range' 1 2 := by decide
example : (List.Ico 2 5).map (3 + ·) ≠ List.Ico 2 (5 + 3) := by decide
example : (List.Ico 2 5).map (3 + ·) ≠ List.Ico (2 + 3) 5 := by decide
example : (List.Ico 2 5).map (· - 1) ≠ List.Ico 2 (5 - 1) := by decide
example : (List.Ico 2 5).map (· - 1) ≠ List.Ico (2 - 1) 5 := by decide
example : (List.Ico 0 2).map (· - 1) ≠ List.Ico (0 - 1) (2 - 1) := by decide

end OmegaProofs

#print axioms OmegaProofs.intervalLength
#print axioms OmegaProofs.intervalSelfEmpty
#print axioms OmegaProofs.intervalSuccSingleton
#print axioms OmegaProofs.intervalNilOfLe
#print axioms OmegaProofs.intervalEmptyIff
#print axioms OmegaProofs.intervalCons
#print axioms OmegaProofs.intervalPredSingleton
#print axioms OmegaProofs.intervalAppend
#print axioms OmegaProofs.intervalSuccTop
#print axioms OmegaProofs.intervalZeroBot
#print axioms OmegaProofs.intervalMapAdd
#print axioms OmegaProofs.intervalMapSub
