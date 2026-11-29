module

public import Mathlib.Data.Int.Order.Units

public section

namespace OmegaProofs.IntegerOrderedUnits

theorem isUnit_iff_abs_eq : ∀ {x : ℤ}, IsUnit x ↔ |x| = 1 :=
  @Int.isUnit_iff_abs_eq

theorem isUnit_sq : ∀ {a : ℤ}, IsUnit a → a ^ 2 = 1 :=
  @Int.isUnit_sq

theorem neg_one_pow_ne_zero : ∀ {n : ℕ}, (-1) ^ n ≠ 0 :=
  @Int.neg_one_pow_ne_zero

theorem sq_eq_one_of_sq_le_three : ∀ {x : ℤ}, x ^ 2 ≤ 3 → x ≠ 0 → x ^ 2 = 1 :=
  @Int.sq_eq_one_of_sq_le_three

theorem sq_eq_one_of_sq_lt_four : ∀ {x : ℤ}, x ^ 2 < 4 → x ≠ 0 → x ^ 2 = 1 :=
  @Int.sq_eq_one_of_sq_lt_four

theorem units_coe_mul_self : ∀ u : ℤˣ, (u : ℤ) * (u : ℤ) = 1 :=
  @Int.units_coe_mul_self

theorem units_div_eq_mul : ∀ (u₁ u₂ : ℤˣ), u₁ / u₂ = u₁ * u₂ :=
  @Int.units_div_eq_mul

theorem units_inv_eq_self : ∀ (u : ℤˣ), u⁻¹ = u :=
  @Int.units_inv_eq_self

theorem units_mul_self : ∀ (u : ℤˣ), u * u = 1 :=
  @Int.units_mul_self

theorem units_pow_eq_pow_mod_two : ∀ (u : ℤˣ) (n : ℕ), u ^ n = u ^ (n % 2) :=
  @Int.units_pow_eq_pow_mod_two

theorem units_pow_two : ∀ (u : ℤˣ), u ^ 2 = 1 :=
  @Int.units_pow_two

theorem units_sq : ∀ (u : ℤˣ), u ^ 2 = 1 :=
  @Int.units_sq

private def signed (s n : ℕ) : ℤ := if s = 0 then n else -(n : ℤ)
private def positive (s n : ℕ) := if s = 0 then n else 0
private def negative (s n : ℕ) := if s = 0 then 0 else n
private def unit (s : ℕ) : ℤˣ := if s = 0 then 1 else -1
private def act (u s : ℕ) : ℕ :=
  if u = 0 then (if s = 0 then 0 else 1) else (if s = 0 then 1 else 0)

-- Both choices for the sign of zero occur. Equality checks both parts and
-- therefore identifies either representation of zero with the other.
example (s n t m : ℕ) : signed s n = signed t m ↔
    positive s n = positive t m ∧ negative s n = negative t m := by
  cases s <;> cases t <;> simp [signed, positive, negative] <;> omega

example (z : ℤ) : ∃ s n : ℕ, signed s n = z := by
  cases z with
  | ofNat n => exact ⟨0, n, rfl⟩
  | negSucc n => exact ⟨1, n+1, rfl⟩

example (s n : ℕ) : (signed s n).natAbs = n := by
  cases s <;> simp [signed]

private theorem unitAction (u s n : ℕ) : signed (act u s) n = signed s n * ↑(unit u) := by
  cases u <;> cases s <;> simp [signed, act, unit]

private theorem allUnits (v : ℤˣ) : ∃ u : ℕ, unit u = v := by
  obtain h | h := Int.units_eq_one_or v
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩


private def powerSign (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => act s (powerSign s n)

private theorem multiplyUnits (s t : ℕ) : unit (act s t) = unit t * unit s := by
  cases s <;> cases t <;> simp [act, unit]

private theorem unitPowers (s n : ℕ) : unit (powerSign s n) = unit s ^ n := by
  induction n with
  | zero => simp [powerSign, unit]
  | succ n ih => simp only [powerSign, multiplyUnits, ih, pow_succ]

private theorem multiplySigned (s t a b : ℕ) :
    signed (act s t) (a*b) = signed t a * signed s b := by
  cases s <;> cases t <;> simp [act, signed]

example (s a n : ℕ) : signed (powerSign s n) (a^n) = signed s a ^ n := by
  induction n with
  | zero => simp [powerSign, signed]
  | succ n ih => simp only [powerSign, pow_succ, multiplySigned, ih]

example (s : ℕ) : (unit s : ℤ) = signed s 1 := by cases s <;> simp [unit,signed]
example (s n : ℕ) : |signed s n| = (n : ℤ) := by cases s <;> simp [signed]
example (s n : ℕ) : IsUnit (signed s n) ↔ ∃ t, signed s n = signed t 1 := by
  constructor
  · rintro ⟨u,hu⟩; obtain ⟨t,rfl⟩ := allUnits u
    refine ⟨t,?_⟩
    cases t <;> simpa [unit,signed] using hu.symm
  · rintro ⟨t,h⟩; rw [h]
    cases t <;> simp [signed]

-- The sign table computes inverse and division for every integer unit.
example (s : ℕ) : unit (act s 0) = (unit s)⁻¹ := by cases s <;> simp [unit,act]
example (s t : ℕ) : unit (act s (act t 0)) = unit s / unit t := by
  cases s <;> cases t <;> simp [unit,act]

private def parity : ℕ → ℕ
  | 0 => 0
  | n+1 => if parity n = 0 then 1 else 0
example (n : ℕ) : parity n = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [parity, ih]; split <;> omega

-- The zero and unit encodings distinguish a genuinely nonzero signed input.
example (s n : ℕ) : signed s n ≠ 0 ↔ ∃ k, n = k+1 := by
  cases s <;> simp [signed]
example (k : ℕ) : k ≤ 3 ↔ ∃ g, 3 = k+g := by
  constructor
  · intro h; exact ⟨3-k,by omega⟩
  · rintro ⟨g,h⟩; omega
example (k : ℕ) : k < 4 ↔ ∃ g, 4 = (k+1)+g := by
  constructor
  · intro h; exact ⟨3-k,by omega⟩
  · rintro ⟨g,h⟩; omega

#print axioms isUnit_iff_abs_eq
#print axioms isUnit_sq
#print axioms neg_one_pow_ne_zero
#print axioms sq_eq_one_of_sq_le_three
#print axioms sq_eq_one_of_sq_lt_four
#print axioms units_coe_mul_self
#print axioms units_div_eq_mul
#print axioms units_inv_eq_self
#print axioms units_mul_self
#print axioms units_pow_eq_pow_mod_two
#print axioms units_pow_two
#print axioms units_sq

end OmegaProofs.IntegerOrderedUnits
