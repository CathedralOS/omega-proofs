module

public import Mathlib.Logic.Equiv.Nat

public section

namespace OmegaProofs.NaturalEquivalences

theorem pairApply : ∀ p : Bool × ℕ, Equiv.boolProdNatEquivNat p = Function.uncurry Nat.bit p :=
  Equiv.boolProdNatEquivNat_apply

theorem pairSymm : ∀ n : ℕ, Equiv.boolProdNatEquivNat.symm n = (n.bodd, n.div2) :=
  Equiv.boolProdNatEquivNat_symm_apply

theorem pairLeft : ∀ p : Bool × ℕ,
    ((Function.uncurry Nat.bit p).bodd, (Function.uncurry Nat.bit p).div2) = p :=
  Equiv.boolProdNatEquivNat._proof_1
theorem pairLeftCurried : ∀ (b : Bool) (n : ℕ),
    (fun k : ℕ => (k.bodd, k.div2)) (Function.uncurry Nat.bit (b, n)) = (b, n) :=
  Equiv.boolProdNatEquivNat._proof_3
theorem pairRight : ∀ n : ℕ, Function.uncurry Nat.bit ((fun k : ℕ => (k.bodd, k.div2)) n) = n :=
  Equiv.boolProdNatEquivNat._proof_4

theorem sumApply :
    ⇑Equiv.natSumNatEquivNat = Sum.elim (fun x => 2 * x) (fun x => 2 * x + 1) :=
  Equiv.natSumNatEquivNat_apply
theorem sumSymm : ∀ n : ℕ, Equiv.natSumNatEquivNat.symm n =
    if n.bodd = true then Sum.inr n.div2 else Sum.inl n.div2 :=
  Equiv.natSumNatEquivNat_symm_apply

-- The Omega operations use zero and one for the two tags. Identify the recursive
-- coordinates with the corresponding mathlib operations on all naturals.
private def double : ℕ → ℕ
  | 0 => 0
  | n+1 => (double n).succ.succ
private def appendBit : ℕ → ℕ → ℕ
  | 0, h => h
  | _+1, h => h.succ
private def toggle : ℕ → ℕ
  | 0 => 1
  | _+1 => 0
private def coordinates : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n+1 => let (b, h) := coordinates n; (toggle b, appendBit b h)

private theorem double_eq (n : ℕ) : double n = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [double, ih, Nat.mul_succ]

example (b : Bool) (n : ℕ) : appendBit b.toNat (double n) = Nat.bit b n := by
  rw [double_eq]
  cases b <;> rfl

private theorem coordinates_eq (n : ℕ) : coordinates n = (n.bodd.toNat, n.div2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coordinates, ih, Nat.bodd_succ, Nat.div2_succ]
    cases n.bodd <;> rfl

example (p q : Bool × ℕ) : p = q ↔ p.1.toNat = q.1.toNat ∧ p.2 = q.2 := by
  obtain ⟨b,n⟩ := p
  obtain ⟨c,m⟩ := q
  cases b <;> cases c <;> simp

example (P : Bool × ℕ → Prop) : (∀ p, P p) ↔ (∀ n, P (false,n)) ∧ (∀ n, P (true,n)) := by
  constructor
  · intro h; exact ⟨fun n => h _, fun n => h _⟩
  · rintro ⟨h₀,h₁⟩ ⟨_ | _,n⟩
    · exact h₀ n
    · exact h₁ n

example (f g : ℕ ⊕ ℕ → ℕ) :
    f = g ↔ (∀ n, f (.inl n) = g (.inl n)) ∧ (∀ n, f (.inr n) = g (.inr n)) := by
  constructor
  · rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨hl,hr⟩; funext x; cases x <;> first | apply hl | apply hr

private def sumCoordinates : ℕ ⊕ ℕ → ℕ × ℕ := Sum.elim (0, ·) (1, ·)

example : Function.Injective sumCoordinates := by
  intro x y h
  cases x <;> cases y <;> simp_all [sumCoordinates]

example (n : ℕ) : sumCoordinates (if n.bodd = true then Sum.inr n.div2 else Sum.inl n.div2) =
    (appendBit n.bodd.toNat 0, n.div2) := by
  cases n.bodd <;> rfl

#print axioms pairApply
#print axioms pairSymm
#print axioms pairLeft
#print axioms pairLeftCurried
#print axioms pairRight
#print axioms sumApply
#print axioms sumSymm

end OmegaProofs.NaturalEquivalences
