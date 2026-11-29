module

public import Mathlib.Algebra.Group.Int.Units
import all Mathlib.Algebra.Group.Int.Units
import Lean

public section

namespace OmegaProofs.IntegerUnitProducts

theorem IsUnit_natAbs_eq : ∀ {u : ℤ}, IsUnit u → u.natAbs = 1 :=
  @Int.IsUnit.natAbs_eq

theorem eq_of_mul_eq_one : ∀ {u v : ℤ}, u * v = 1 → u = v :=
  @Int.eq_of_mul_eq_one

theorem eq_one_or_neg_one_of_mul_eq_neg_one : ∀ {u v : ℤ}, u * v = -1 → u = 1 ∨ u = -1 :=
  @Int.eq_one_or_neg_one_of_mul_eq_neg_one

theorem eq_one_or_neg_one_of_mul_eq_neg_oneBoth : ∀ {u v : ℤ}, u * v = -1 → u = 1 ∧ v = -1 ∨ u = -1 ∧ v = 1 :=
  @Int.eq_one_or_neg_one_of_mul_eq_neg_one'

theorem eq_one_or_neg_one_of_mul_eq_one : ∀ {u v : ℤ}, u * v = 1 → u = 1 ∨ u = -1 :=
  @Int.eq_one_or_neg_one_of_mul_eq_one

theorem unitFactors : ∀ {u v : ℤ}, u * v = 1 → u = 1 ∧ v = 1 ∨ u = -1 ∧ v = -1 :=
  @Int.eq_one_or_neg_one_of_mul_eq_one'

theorem unitSums : ∀ {a b c d : ℤ},
  IsUnit a → IsUnit b → IsUnit c → IsUnit d → (a + b = c + d ↔ a = c ∧ b = d ∨ a = d ∧ b = c) :=
  @Int.isUnit_add_isUnit_eq_isUnit_add_isUnit

theorem isUnit_eq_one_or : ∀ {u : ℤ}, IsUnit u → u = 1 ∨ u = -1 :=
  @Int.isUnit_eq_one_or

theorem isUnit_eq_or_eq_neg : ∀ {u v : ℤ}, IsUnit u → IsUnit v → u = v ∨ u = -v :=
  @Int.isUnit_eq_or_eq_neg

theorem isUnit_iff : ∀ {u : ℤ}, IsUnit u ↔ u = 1 ∨ u = -1 :=
  @Int.isUnit_iff

theorem isUnit_iff_natAbs_eq : ∀ {u : ℤ}, IsUnit u ↔ u.natAbs = 1 :=
  @Int.isUnit_iff_natAbs_eq

theorem isUnit_mul_self : ∀ {u : ℤ}, IsUnit u → u * u = 1 :=
  @Int.isUnit_mul_self

theorem isUnit_ne_iff_eq_neg : ∀ {u v : ℤ}, IsUnit u → IsUnit v → (u ≠ v ↔ u = -v) :=
  @Int.isUnit_ne_iff_eq_neg

theorem mul_eq_neg_one_iff_eq_one_or_neg_one : ∀ {u v : ℤ}, u * v = -1 ↔ u = 1 ∧ v = -1 ∨ u = -1 ∧ v = 1 :=
  @Int.mul_eq_neg_one_iff_eq_one_or_neg_one

theorem unitProductIff : ∀ {u v : ℤ}, u * v = 1 ↔ u = 1 ∧ v = 1 ∨ u = -1 ∧ v = -1 :=
  @Int.mul_eq_one_iff_eq_one_or_neg_one

theorem natAbs_of_isUnit : ∀ {u : ℤ}, IsUnit u → u.natAbs = 1 :=
  @Int.natAbs_of_isUnit

theorem ofNat_isUnit : ∀ {n : ℕ}, IsUnit (n : ℤ) ↔ IsUnit n :=
  @Int.ofNat_isUnit

set_option linter.auxLemma false in
theorem ofNat_isUnit_simp_1 : ∀ {n : ℕ}, IsUnit (n : ℤ) = IsUnit n :=
  @Int.ofNat_isUnit._simp_1

theorem units_natAbs : ∀ u : ℤˣ, (u : ℤ).natAbs = 1 :=
  @Int.units_natAbs

theorem classifiedSums : ∀
  {a b c d : ℤ},
  a = 1 ∨ a = -1 → b = 1 ∨ b = -1 → c = 1 ∨ c = -1 → d = 1 ∨ d = -1 → (a + b = c + d ↔ a = c ∧ b = d ∨ a = d ∧ b = c) :=
  @Int.isUnit_add_isUnit_eq_isUnit_add_isUnit._proof_1_1

theorem isUnit_iff_natAbs_eq_simp_1_1 : ∀ {a : ℤ} {n : ℕ},
  (a.natAbs = n) = (a = ↑n ∨ a = -↑n) :=
  @Int.isUnit_iff_natAbs_eq._simp_1_1

theorem isUnit_iff_natAbs_eq_simp_1_2 : ∀ {u : ℤ},
  IsUnit u = (u = 1 ∨ u = -1) :=
  @Int.isUnit_iff_natAbs_eq._simp_1_2

theorem ofNat_isUnit_simp_1_1 : ∀ {u : ℤ}, IsUnit u = (u.natAbs = 1) :=
  @Int.ofNat_isUnit._simp_1_1

open Lean Elab Command in
run_elab
  let moduleName := Name.num `_private.Mathlib.Algebra.Group.Int.Units 0
  for (wrapper, suffix) in [
      (`OmegaProofs.IntegerUnitProducts.classifiedSums, `Int.isUnit_add_isUnit_eq_isUnit_add_isUnit._proof_1_1),
      (`OmegaProofs.IntegerUnitProducts.isUnit_iff_natAbs_eq_simp_1_1, `Int.isUnit_iff_natAbs_eq._simp_1_1),
      (`OmegaProofs.IntegerUnitProducts.isUnit_iff_natAbs_eq_simp_1_2, `Int.isUnit_iff_natAbs_eq._simp_1_2),
      (`OmegaProofs.IntegerUnitProducts.ofNat_isUnit_simp_1_1, `Int.ofNat_isUnit._simp_1_1)] do
    let .thmInfo info ← getConstInfo wrapper | throwError "expected theorem {wrapper}"
    let .const actual _ := info.value | throwError "expected direct reference in {wrapper}"
    unless actual == moduleName ++ suffix do throwError "wrong private constant in {wrapper}"

private def signed (s n : ℕ) : ℤ := if s = 0 then n else -(n : ℤ)
private def positive (s n : ℕ) := if s = 0 then n else 0
private def negative (s n : ℕ) := if s = 0 then 0 else n
private def sign (s : ℕ) : ℕ := if s = 0 then 0 else 1
private def flip (s : ℕ) : ℕ := if s = 0 then 1 else 0
private def act (s t : ℕ) := if s = 0 then sign t else flip t

-- Start with the value and inverse of an arbitrary unit, before classifying either.
private theorem allIntegers (z : ℤ) : ∃ s n : ℕ, signed s n = z := by
  cases z with
  | ofNat n => exact ⟨0,n,rfl⟩
  | negSucc n => exact ⟨1,n+1,rfl⟩
example (u : ℤˣ) : ∃ s n t m : ℕ, signed s n = u ∧ signed t m = ↑u⁻¹ ∧
    signed s n * signed t m = 1 := by
  obtain ⟨s,n,hs⟩ := allIntegers u
  obtain ⟨t,m,ht⟩ := allIntegers ↑u⁻¹
  exact ⟨s,n,t,m,hs,ht,by rw [hs,ht]; exact u.mul_inv⟩
example (s n t m : ℕ) : signed (act s t) (n*m) = signed s n * signed t m := by
  cases s <;> cases t <;> simp [act, sign, flip, signed, Int.mul_neg, Int.neg_mul]
example (s n t m : ℕ) : signed s n = signed t m ↔
    positive s n = positive t m ∧ negative s n = negative t m := by
  cases s <;> cases t <;> simp [signed,positive,negative] <;> omega
example (s : ℕ) : signed (sign s) 1 = 1 ∨ signed (sign s) 1 = -1 := by
  cases s <;> simp [sign,signed]
example (s t : ℕ) : signed s 1 ≠ signed t 1 ↔ act s t = 1 := by
  cases s <;> cases t <;> simp [signed,act,sign,flip]
example (s t : ℕ) : signed s 1 = -(signed t 1) ↔ flip (act s (flip t)) = 1 := by
  cases s <;> cases t <;> simp [signed,act,sign,flip]


-- A product witness constructs a unit with exactly the supplied integer value.
-- Commutativity supplies the second inverse equation.
example (z : ℤ) : IsUnit z ↔ ∃ s n : ℕ, z * signed s n = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨s,n,h⟩ := allIntegers ↑u⁻¹
    exact ⟨s,n,by rw [h]; exact u.mul_inv⟩
  · rintro ⟨s,n,h⟩
    exact ⟨⟨z,signed s n,h,by simpa [mul_comm] using h⟩,rfl⟩
example (n : ℕ) : IsUnit n ↔ ∃ m : ℕ, n*m = 1 := by
  constructor
  · rintro ⟨u,rfl⟩; exact ⟨u.inv,u.mul_inv⟩
  · rintro ⟨m,h⟩; exact ⟨⟨n,m,h,by simpa [mul_comm] using h⟩,rfl⟩

example (s n : ℕ) : (signed s n).natAbs = n := by cases s <;> simp [signed]
example (s n m : ℕ) : signed s n = (m : ℤ) ∨ signed s n = -(m : ℤ) ↔ n = m := by
  cases s <;> simp [signed] <;> omega
example (s t : ℕ) : act s t = 0 ↔ signed s 1 = signed t 1 := by
  cases s <;> cases t <;> simp [act,sign,flip,signed]
example (s t : ℕ) : act s t = 1 ↔ signed s 1 = -(signed t 1) := by
  cases s <;> cases t <;> simp [act,sign,flip,signed]

-- At unit magnitude, counting the negative signs determines the integer sum.
example (s t u v : ℕ) :
    signed s 1 + signed t 1 = signed u 1 + signed v 1 ↔ sign s + sign t = sign u + sign v := by
  cases s <;> cases t <;> cases u <;> cases v <;> simp [sign, signed]
private def choose (x a b : ℕ) := if x = 0 then a else b
private def samePair (s t u v : ℕ) := choose (flip (act s u)) 0 (flip (act t v))
example (s t u v : ℕ) :
    choose (samePair s t u v) (samePair s t v u) 1 = 1 ↔
      (signed s 1 = signed u 1 ∧ signed t 1 = signed v 1) ∨
      (signed s 1 = signed v 1 ∧ signed t 1 = signed u 1) := by
  cases s <;> cases t <;> cases u <;> cases v <;> simp [choose, samePair, act, sign, flip, signed]
example (a b : ℕ) : flip ((a-b)+(b-a)) = 1 ↔ a=b := by
  simp [flip]; omega
example (p q : Prop) : (p = q) ↔ (p ↔ q) := ⟨Iff.of_eq, propext⟩

#print axioms IsUnit_natAbs_eq
#print axioms eq_of_mul_eq_one
#print axioms eq_one_or_neg_one_of_mul_eq_neg_one
#print axioms eq_one_or_neg_one_of_mul_eq_neg_oneBoth
#print axioms eq_one_or_neg_one_of_mul_eq_one
#print axioms unitFactors
#print axioms unitSums
#print axioms isUnit_eq_one_or
#print axioms isUnit_eq_or_eq_neg
#print axioms isUnit_iff
#print axioms isUnit_iff_natAbs_eq
#print axioms isUnit_mul_self
#print axioms isUnit_ne_iff_eq_neg
#print axioms mul_eq_neg_one_iff_eq_one_or_neg_one
#print axioms unitProductIff
#print axioms natAbs_of_isUnit
#print axioms ofNat_isUnit
#print axioms ofNat_isUnit_simp_1
#print axioms units_natAbs
#print axioms classifiedSums
#print axioms isUnit_iff_natAbs_eq_simp_1_1
#print axioms isUnit_iff_natAbs_eq_simp_1_2
#print axioms ofNat_isUnit_simp_1_1

end OmegaProofs.IntegerUnitProducts
