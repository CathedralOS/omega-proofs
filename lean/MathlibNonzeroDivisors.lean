module

public import Mathlib.Algebra.Order.Monoid.PNat
import all Mathlib.Algebra.Order.Monoid.PNat
import Lean

public section

namespace OmegaProofs.NonzeroDivisors

set_option linter.auxLemma false

abbrev forward (x : ℕ+) : nonZeroDivisors ℕ := ⟨x.val, PNat.equivNonZeroDivisorsNat._proof_1 x⟩
abbrev backward (x : nonZeroDivisors ℕ) : ℕ+ := ⟨x.val, PNat.equivNonZeroDivisorsNat._proof_3 x⟩

theorem divisor : ∀ x : ℕ+, (x : ℕ) ∈ nonZeroDivisors ℕ := PNat.equivNonZeroDivisorsNat._proof_1
theorem positive : ∀ x : nonZeroDivisors ℕ, 0 < (x : ℕ) := PNat.equivNonZeroDivisorsNat._proof_3
theorem leftInverse : Function.LeftInverse backward forward := PNat.equivNonZeroDivisorsNat._proof_4
theorem rightInverse : Function.RightInverse backward forward := PNat.equivNonZeroDivisorsNat._proof_5
theorem mul : ∀ x y : ℕ+, forward (x*y) = forward x * forward y := PNat.equivNonZeroDivisorsNat._proof_6
theorem le : ∀ {a b : ℕ+}, forward a ≤ forward b ↔ a ≤ b := @PNat.equivNonZeroDivisorsNat._proof_7

theorem castForward : ∀ x : ℕ+, (PNat.equivNonZeroDivisorsNat x : ℕ) = x :=
  PNat.equivNonZeroDivisorsNat_apply_coe
theorem castBackward : ∀ x : nonZeroDivisors ℕ, (PNat.equivNonZeroDivisorsNat.symm x : ℕ) = x :=
  PNat.equivNonZeroDivisorsNat_symm_apply_coe

theorem positiveNonzero : ∀ {n : ℕ}, (0 < n) = (n ≠ 0) := @PNat.equivNonZeroDivisorsNat._simp_2
open Lean Elab Command in
run_elab
  let .thmInfo info ← getConstInfo `OmegaProofs.NonzeroDivisors.positiveNonzero | throwError "expected theorem"
  let origin := Name.num `_private.Mathlib.Algebra.Order.Monoid.PNat 0 ++ `PNat.equivNonZeroDivisorsNat._simp_2
  unless info.value == mkConst origin do throwError "wrong private declaration"

-- These coordinates cover both subtypes. The one-factor test used to prove
-- strict positivity follows directly from the definition of non-zero-divisors.
example (d : ℕ) : d ∈ nonZeroDivisors ℕ ↔
    (∀ b, d*b = 0 ↔ b = 0) ∧ (∀ b, b*d = 0 ↔ b = 0) := by
  rw [mem_nonZeroDivisors_iff]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨fun b => ⟨hl b, fun h => by simp [h]⟩, fun b => ⟨hr b, fun h => by simp [h]⟩⟩
  · rintro ⟨hl,hr⟩; exact ⟨fun b => (hl b).mp, fun b => (hr b).mp⟩

example {d : ℕ} (hd : d ∈ nonZeroDivisors ℕ) : d*1 ≠ 0 := fun h =>
  Nat.one_ne_zero ((mem_nonZeroDivisors_iff.mp hd).1 1 h)

example (d : ℕ) : d ∈ nonZeroDivisors ℕ ↔ ∃ w : ℕ, d = w+1 := by
  simp only [mem_nonZeroDivisors_iff_ne_zero]
  constructor
  · intro h; exact ⟨d-1, by omega⟩
  · rintro ⟨w,rfl⟩; simp

example (p : ℕ+) : p.natPred.succPNat = p := PNat.succPNat_natPred p
example (a b : ℕ) : (((a.succPNat * b.succPNat : ℕ+) : ℕ)) = ((a+1)*b+a)+1 := by
  change (a+1)*(b+1) = _
  rw [Nat.mul_succ]
  omega

example (a b : ℕ) : a ≤ b ↔ a-b = 0 := Nat.sub_eq_zero_iff_le.symm
example (d : ℕ) : 0 < d ↔ 1-d = 0 := by omega
example (P Q : Prop) : P = Q ↔ (P ↔ Q) := ⟨Iff.of_eq, propext⟩

#print axioms divisor
#print axioms positive
#print axioms leftInverse
#print axioms rightInverse
#print axioms mul
#print axioms le
#print axioms castForward
#print axioms castBackward
#print axioms positiveNonzero

end OmegaProofs.NonzeroDivisors
