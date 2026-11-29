import Mathlib.Data.List.TakeDrop

namespace OmegaProofs

variable {α : Type u}

-- The Omega recurrence uses the same fallback head and total list tail as takeD.
private def padded (n : Nat) (xs : List α) (pad : α) : List α :=
  match n with
  | 0 => []
  | n + 1 => xs.headD pad :: padded n xs.tail pad

example (n : Nat) (xs : List α) (pad : α) : padded n xs pad = List.takeD n xs pad := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp only [padded, List.takeD, ih]

private def ordinaryTake (n : Nat) (xs : List α) : List α :=
  match n with
  | 0 => []
  | n + 1 =>
    match xs with
    | [] => []
    | a :: _ => a :: ordinaryTake n xs.tail

example (n : Nat) (xs : List α) : ordinaryTake n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [ordinaryTake, ih]

-- The Omega prefix/suffix parameters realize precisely the lengths that fit.
private theorem fits_iff_split (xs : List α) (n : Nat) :
    n ≤ xs.length ↔ ∃ pre suf, xs = pre ++ suf ∧ n = pre.length := by
  constructor
  · intro h
    exact ⟨xs.take n, xs.drop n, (List.take_append_drop n xs).symm, by simp [List.length_take, h]⟩
  · rintro ⟨pre, suf, rfl, rfl⟩
    simp

theorem paddedLength (n : Nat) (xs : List α) (pad : α) : (List.takeD n xs pad).length = n :=
  List.takeD_length n xs pad

theorem paddedLeft (xs ys : List α) (pad : α) : List.takeD xs.length (xs ++ ys) pad = xs :=
  List.takeD_left xs ys pad

theorem paddedEqTake (n : Nat) (xs : List α) (pad : α) (h : n ≤ xs.length) :
    List.takeD n xs pad = xs.take n := List.takeD_eq_take pad h

example (pad : α) :
    (∀ (n : Nat) (xs : List α), n ≤ xs.length → List.takeD n xs pad = xs.take n) ↔
    (∀ (pre suf : List α), List.takeD pre.length (pre ++ suf) pad = (pre ++ suf).take pre.length) := by
  constructor
  · intro h pre suf
    exact h _ _ (by simp)
  · intro h n xs fits
    obtain ⟨pre, suf, rfl, rfl⟩ := (fits_iff_split xs n).mp fits
    exact h pre suf

example : (List.takeD 2 ([] : List Bool) true).length ≠ 0 := by decide
example : List.takeD [true].length ([true] ++ [false]) true ≠ [false] := by decide
example : List.takeD [true].length ([true] ++ [false, false]) true ≠ ([true] ++ [false, false]).take [false, false].length := by decide
example : List.takeD 1 ([] : List Bool) true ≠ ([] : List Bool).take 1 := by decide

end OmegaProofs

#print axioms OmegaProofs.paddedLength
#print axioms OmegaProofs.paddedLeft
#print axioms OmegaProofs.paddedEqTake
