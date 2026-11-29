module

public import Mathlib.Data.Int.Associated

public section

namespace OmegaProofs.IntAssociated

theorem magnitudeIff : ∀ {a b : ℤ}, a.natAbs = b.natAbs ↔ Associated a b :=
  @Int.natAbs_eq_iff_associated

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

example (s n t m : ℕ) : Associated (signed s n) (signed t m) ↔
    ∃ u : ℕ, signed (act u s) n = signed t m := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨u,rfl⟩ := allUnits v
    exact ⟨u, (unitAction u s n).trans h⟩
  · rintro ⟨u,h⟩
    exact ⟨unit u, (unitAction u s n).symm.trans h⟩

#print axioms magnitudeIff

end OmegaProofs.IntAssociated
