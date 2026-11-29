module

public import Mathlib.Data.Nat.Cast.NeZero
import all Mathlib.Data.Nat.Cast.NeZero
import Lean

public section

namespace OmegaProofs.NonzeroNaturalCast

theorem cast_ne : ∀ (n : ℕ) (R : Type*) [AddMonoidWithOne R] [NeZero (n : R)], (n : R) ≠ 0 :=
  @NeZero.natCast_ne
theorem reflect_nonzero : ∀ (R : Type*) [AddMonoidWithOne R] {n : ℕ} [NeZero (n : R)], NeZero n :=
  @NeZero.of_neZero_natCast
theorem one_le : ∀ {n : ℕ} [NeZero n], 1 ≤ n :=
  @NeZero.one_le
theorem positive_of_cast : ∀ (R : Type*) [AddMonoidWithOne R] {n : ℕ} [NeZero (n : R)], 0 < n :=
  @NeZero.pos_of_neZero_natCast
theorem private_one_le : ∀ {n : ℕ}, n ≠ 0 → 1 ≤ n :=
  @NeZero.one_le._proof_1_1

open Lean Elab Command in
run_elab
  let .thmInfo info ← getConstInfo `OmegaProofs.NonzeroNaturalCast.private_one_le | throwError "expected a theorem"
  let .const original _ := info.value | throwError "expected a direct private reference"
  unless original == Name.num `_private.Mathlib.Data.Nat.Cast.NeZero 0 ++ `NeZero.one_le._proof_1_1 do
    throwError "unexpected private theorem {original}"

-- These are the three inputs to reflection for the ordinary natural-number cast.
example {R : Type*} [AddMonoidWithOne R] {n : ℕ} [h : NeZero (n : R)] :
    ((0 : ℕ) : R) = 0 ∧ (∀ {a b : ℕ}, a = b → (a : R) = (b : R)) ∧ ((n : R) = 0 → False) :=
  ⟨Nat.cast_zero, fun e => congrArg (fun x : ℕ => (x : R)) e, h.out⟩

-- The zero/successor eliminator supplies the predecessor used by both order bounds.
example (n : ℕ) (Q : Prop) (z : n = 0 → Q) (s : ∀ k : ℕ, n = k.succ → Q) : Q := by
  cases n with
  | zero => exact z rfl
  | succ k => exact s k rfl

example (n : ℕ) : (1 ≤ n ↔ ∃ k : ℕ, n = k.succ) ∧ (0 < n ↔ ∃ k : ℕ, n = k.succ) := by
  cases n <;> simp
example (n : ℕ) : NeZero n ↔ (n = 0 → False) := ⟨fun h => h.out, fun h => ⟨h⟩⟩

#print axioms cast_ne
#print axioms reflect_nonzero
#print axioms one_le
#print axioms positive_of_cast
#print axioms private_one_le

end OmegaProofs.NonzeroNaturalCast
