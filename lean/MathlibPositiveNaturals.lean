module

public import Mathlib.Data.PNat.Equiv
public import Mathlib.Order.SuccPred.PNat

public section

namespace OmegaProofs.PositiveNaturals

theorem forward : ⇑Equiv.pnatEquivNat = PNat.natPred := Equiv.pnatEquivNat_apply
theorem backward : ⇑Equiv.pnatEquivNat.symm = Nat.succPNat := Equiv.pnatEquivNat_symm_apply

theorem noMax : NoMaxOrder ℕ+ := PNat.instNoMaxOrder
theorem succAddOne (n : ℕ+) : Order.succ n = n+1 := PNat.succ_eq_add_one n

set_option linter.auxLemma false in
theorem succReflexive : ∀ x : ℕ+, Order.succ x = Order.succ x := PNat.instSuccAddOrder._proof_1
set_option linter.auxLemma false in
theorem oneNonzero : NeZero (0+1 : ℕ) := PNat.instSuccOrder._proof_1
set_option linter.auxLemma false in
theorem compareSelf : ∀ {a b : ℕ+}, a+1 ≤ b ↔ a+1 ≤ b := @PNat.instSuccOrder._proof_2

-- The unique predecessor k represents the positive natural with value k+1.
example (p : ℕ+) : ∃! k : ℕ, k.succPNat = p := by
  refine ⟨p.natPred, PNat.succPNat_natPred p, ?_⟩
  intro k h
  simpa using congrArg PNat.natPred h

example (f g : ℕ+ → ℕ) : f = g ↔ ∀ k : ℕ, f k.succPNat = g k.succPNat := by
  constructor
  · rintro rfl; exact fun _ => rfl
  · intro h; funext p; simpa using h p.natPred

example (f g : ℕ → ℕ+) : f = g ↔ ∀ k : ℕ, (f k : ℕ) = (g k : ℕ) := by
  exact ⟨fun h => h ▸ fun _ => rfl, fun h => funext fun k => Subtype.ext (h k)⟩

example (p : ℕ+) : p.natPred = (p : ℕ) - 1 := rfl
example (n : ℕ) : (n.succPNat : ℕ) = n.succ := rfl
example (n : ℕ) : ((Order.succ n.succPNat : ℕ+) : ℕ) = n.succ.succ := rfl
example (a b : ℕ+) : a ≤ b ↔ (a : ℕ) - b = 0 := Nat.sub_eq_zero_iff_le.symm
example (a b : ℕ+) : a < b ↔ ((a : ℕ)+1) - b = 0 := Nat.sub_eq_zero_iff_le.symm
example (n : ℕ) : NeZero n ↔ 1 - n = 0 := by
  rw [neZero_iff]
  omega

example : NoMaxOrder ℕ+ ↔ ∀ p : ℕ+, ∃ q : ℕ+, p < q :=
  ⟨fun h => h.exists_gt, fun h => ⟨h⟩⟩

#print axioms forward
#print axioms backward
#print axioms noMax
#print axioms succAddOne
#print axioms succReflexive
#print axioms oneNonzero
#print axioms compareSelf

end OmegaProofs.PositiveNaturals
