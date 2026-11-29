module

public import Mathlib.Data.Int.Order.Lemmas

public section

namespace OmegaProofs.IntegerSquareOrder

theorem eqIff : ∀ {a b : ℤ}, a.natAbs = b.natAbs ↔ a*a = b*b :=
  @Int.natAbs_eq_iff_mul_self_eq
theorem leIff : ∀ {a b : ℤ}, a.natAbs ≤ b.natAbs ↔ a*a ≤ b*b :=
  @Int.natAbs_le_iff_mul_self_le
theorem ltIff : ∀ {a b : ℤ}, a.natAbs < b.natAbs ↔ a*a < b*b :=
  @Int.natAbs_lt_iff_mul_self_lt
theorem absSqrt : ∀ {a b : ℤ}, 0 ≤ b → (|a| ≤ b.sqrt ↔ a*a ≤ b) :=
  @Int.abs_le_sqrt
theorem absSqrtPow : ∀ {a b : ℤ}, 0 ≤ b → (|a| ≤ b.sqrt ↔ a^2 ≤ b) :=
  @Int.abs_le_sqrt_iff_sq_le

-- Arbitrary natural magnitudes account for every signed input on both sides.
-- Strict comparison follows from reflecting equality as well as order.
example (a : ℤ) : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs _
example (a : ℤ) : a*a = (a.natAbs * a.natAbs : ℕ) := Int.natAbs_mul_self.symm
example (n : ℕ) : (n : ℤ).natAbs = n := rfl
example (a : ℤ) : a^2 = a*a := pow_two a
example {a b f g : ℕ} (hle : a ≤ b ↔ f ≤ g) (heq : a = b ↔ f = g) :
    a < b ↔ f < g := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  exact and_congr hle (not_congr heq)

-- An offset witnesses the order relation without a bound on the endpoints.
example (a b : ℕ) : a ≤ b ↔ ∃ d, b = a+d := by
  constructor
  · intro h; exact ⟨b-a, by omega⟩
  · rintro ⟨d,rfl⟩; omega

-- Every natural lies in a square interval. The upper endpoint is excluded,
-- so the represented root is unique even at consecutive-square boundaries.
example (n : ℕ) : ∃ k r g : ℕ, n = k*k+r ∧ 2*k = g+r := by
  let k := n.sqrt
  have lo : k*k ≤ n := Nat.sqrt_le n
  have hi : n ≤ k*k+k+k := Nat.sqrt_le_add n
  exact ⟨k,n-k*k,2*k-(n-k*k),by omega,by omega⟩

example (k r g : ℕ) (h : 2*k = g+r) : (k*k+r).sqrt = k := by
  symm
  refine Nat.eq_sqrt.mpr ⟨by omega, ?_⟩
  simp only [Nat.succ_mul, Nat.mul_succ]
  omega

private def signed (s n : ℕ) : ℤ := if s = 0 then n else -(n : ℤ)
private def pos (s n : ℕ) := if s = 0 then n else 0
private def neg (s n : ℕ) := if s = 0 then 0 else n
example (z : ℤ) : ∃ s n : ℕ, signed s n = z := by
  cases z with
  | ofNat n => exact ⟨0,n,rfl⟩
  | negSucc n => exact ⟨1,n+1,rfl⟩
example (s n : ℕ) : (signed s n).toNat = pos s n := by cases s <;> simp [signed,pos]
example (s n : ℕ) : 0 ≤ signed s n ↔ neg s n = 0 := by cases s <;> simp [signed,neg]
example (s n a : ℕ) : (a : ℤ) ≤ signed s n ↔ neg s n = 0 ∧ a ≤ pos s n := by
  cases s <;> simp [signed,neg,pos]
  omega

#print axioms eqIff
#print axioms leIff
#print axioms ltIff
#print axioms absSqrt
#print axioms absSqrtPow

end OmegaProofs.IntegerSquareOrder
