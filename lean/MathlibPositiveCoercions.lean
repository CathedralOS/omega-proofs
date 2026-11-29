module

public import Mathlib.Tactic.PNatToNat
import all Mathlib.Tactic.PNatToNat
import Lean

public section

namespace OmegaProofs.PositiveCoercions

open Mathlib.Tactic.PNatToNat

theorem eqIff (a b : ℕ+) : a = b ↔ (a : ℕ) = b := coe_inj a b
theorem leIff (a b : ℕ+) : a ≤ b ↔ (a : ℕ) ≤ b := coe_le_coe a b
theorem ltIff (a b : ℕ+) : a < b ↔ (a : ℕ) < b := coe_lt_coe a b

set_option linter.auxLemma false in
theorem eqProp : ∀ a b : ℕ+, (a = b) = ((a : ℕ) = b) := coe_inj._simp_1
set_option linter.auxLemma false in
theorem leProp : ∀ a b : ℕ+, (a ≤ b) = ((a : ℕ) ≤ b) := coe_le_coe._simp_1
set_option linter.auxLemma false in
theorem ltProp : ∀ a b : ℕ+, (a < b) = ((a : ℕ) < b) := coe_lt_coe._simp_1

theorem subCast (a b : ℕ+) : ((a-b : ℕ+) : ℕ) = (a : ℕ)-1-b+1 := sub_coe a b

theorem whenLt : ∀ a b : ℕ, b < a → a-b = a-1-b+1 := sub_coe._proof_1_2
theorem whenNotLt : ∀ a b : ℕ, ¬ b < a → 1 = a-1-b+1 := sub_coe._proof_1_3
theorem privateLt : ∀ a b : ℕ+, (a < b) = ((a : ℕ) < b) := sub_coe._simp_1_1

open Lean Elab Command in
run_elab
  let modulePrefix := Name.num `_private.Mathlib.Tactic.PNatToNat 0
  for (wrapper, suffix) in [
      (`OmegaProofs.PositiveCoercions.whenLt, `Mathlib.Tactic.PNatToNat.sub_coe._proof_1_2),
      (`OmegaProofs.PositiveCoercions.whenNotLt, `Mathlib.Tactic.PNatToNat.sub_coe._proof_1_3),
      (`OmegaProofs.PositiveCoercions.privateLt, `Mathlib.Tactic.PNatToNat.sub_coe._simp_1_1)] do
    let .thmInfo info ← getConstInfo wrapper | throwError "expected a theorem at {wrapper}"
    unless info.value == mkConst (modulePrefix ++ suffix) do throwError "wrong private declaration in {wrapper}"

-- All positive naturals occur, with their index and their value giving the same comparisons.
example (p : ℕ+) : p.natPred.succPNat = p := PNat.succPNat_natPred p
example (m n : ℕ) : m.succPNat = n.succPNat ↔ m = n := by simp
example (m n : ℕ) : m.succPNat ≤ n.succPNat ↔ m ≤ n := by simp
example (m n : ℕ) : m.succPNat < n.succPNat ↔ m < n := by simp
example (P Q : Prop) : (P = Q) ↔ (P ↔ Q) := ⟨Iff.of_eq, propext⟩
example (a b : ℕ) : a-b = 0 ↔ a ≤ b := Nat.sub_eq_zero_iff_le
example (a b : ℕ) : b < a ↔ ∃ w, a-b = w+1 := by
  constructor
  · intro h; exact ⟨a-b-1, by omega⟩
  · rintro ⟨w,hw⟩; omega

-- Positive subtraction saturates at one. Ordinary natural subtraction saturates at zero.
example (a b : ℕ+) : ((a-b : ℕ+) : ℕ) = max 1 ((a : ℕ)-b) := by
  rw [_root_.PNat.sub_coe]
  split <;> rename_i h
  · have : (b : ℕ) < a := h
    omega
  · have : ¬(b : ℕ) < a := h
    omega

#print axioms eqIff
#print axioms leIff
#print axioms ltIff
#print axioms eqProp
#print axioms leProp
#print axioms ltProp
#print axioms subCast
#print axioms whenLt
#print axioms whenNotLt
#print axioms privateLt

end OmegaProofs.PositiveCoercions
