module

public import Mathlib.Data.Int.Sqrt

public section

namespace OmegaProofs.IntegerSqrt

theorem definition : ∀ z : ℤ, Int.sqrt z = (z.toNat.sqrt : ℤ) := Int.sqrt.eq_1
theorem square : ∀ n : ℤ, Int.sqrt (n*n) = (n.natAbs : ℤ) := Int.sqrt_eq
theorem existsSquare : ∀ x : ℤ, (∃ n : ℤ, n*n = x) ↔ Int.sqrt x * Int.sqrt x = x := Int.exists_mul_self
theorem nonnegative : ∀ n : ℤ, 0 ≤ Int.sqrt n := Int.sqrt_nonneg
theorem natCast : ∀ n : ℕ, Int.sqrt (n : ℤ) = (n.sqrt : ℤ) := Int.sqrt_natCast
theorem ofNat : ∀ n : ℕ, Int.sqrt (OfNat.ofNat n) = ((OfNat.ofNat n : ℕ).sqrt : ℤ) := Int.sqrt_ofNat

-- The two fields of Omega's recursive state track the current root and the
-- remaining steps before the next square changes that root.
private def choose (field a b : ℕ) := if field = 0 then a else b
private def tick (field r g : ℕ) :=
  choose field (choose g (r+1) r) (choose g ((r+1)+(r+1)) g.pred)
private def state : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, field => tick field (state n 0) (state n 1)

private theorem invariant (n : ℕ) :
    state n 0 * state n 0 ≤ n ∧ n + state n 1 = state n 0 * state n 0 + 2 * state n 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change tick 0 (state n 0) (state n 1) * tick 0 (state n 0) (state n 1) ≤ n+1 ∧
      n+1 + tick 1 (state n 0) (state n 1) =
        tick 0 (state n 0) (state n 1) * tick 0 (state n 0) (state n 1) + 2*tick 0 (state n 0) (state n 1)
    rcases ih with ⟨hb,he⟩
    cases hg : state n 1 with
    | zero => rw [hg] at he; simp [tick, choose, Nat.mul_succ, Nat.succ_mul]; omega
    | succ g => rw [hg] at he; simp [tick, choose]; omega

private theorem root_eq (n : ℕ) : state n 0 = n.sqrt := by
  obtain ⟨hle,he⟩ := invariant n
  refine Nat.eq_sqrt.mpr ⟨hle, ?_⟩
  simp only [Nat.mul_succ, Nat.succ_mul]
  omega

private def signed (s n : ℕ) : ℤ := if s = 0 then n else -(n : ℤ)
private def pos (s n : ℕ) := if s = 0 then n else 0
private def neg (s n : ℕ) := if s = 0 then 0 else n

example (z : ℤ) : ∃ s n : ℕ, signed s n = z := by
  cases z with
  | ofNat n => exact ⟨0,n,rfl⟩
  | negSucc n => exact ⟨1,n+1,rfl⟩

example (s n : ℕ) : (signed s n).toNat = pos s n := by cases s <;> simp [signed,pos]
example (s n : ℕ) : (signed s n).natAbs = n := by cases s <;> simp [signed]
example (s n : ℕ) : 0 ≤ signed s n ↔ neg s n = 0 := by cases s <;> simp [signed,neg]
example (s n : ℕ) : signed s n * signed s n = (n*n : ℕ) := by cases s <;> simp [signed, Int.neg_mul_neg]
example (k s n : ℕ) : (k : ℤ) = signed s n ↔ k = pos s n ∧ neg s n = 0 := by
  cases s <;> simp [signed,pos,neg] <;> omega

#print axioms definition
#print axioms square
#print axioms existsSquare
#print axioms nonnegative
#print axioms natCast
#print axioms ofNat

end OmegaProofs.IntegerSqrt
