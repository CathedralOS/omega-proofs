import Mathlib.Algebra.Group.Nat.Units

namespace OmegaProofs.NatUnits

theorem unitsEqOne (u : ℕˣ) : u = 1 := Nat.units_eq_one u
theorem addUnitsEqZero (u : AddUnits ℕ) : u = 0 := Nat.addUnits_eq_zero u
theorem isUnitIff {n : ℕ} : IsUnit n ↔ n = 1 := Nat.isUnit_iff
theorem isAddUnitIff {n : ℕ} : IsAddUnit n ↔ n = 0 := Nat.isAddUnit_iff

-- Omega passes the value, inverse and both inverse laws as separate parameters.
example (u : ℕˣ) : u = 1 ↔ u.val = 1 ∧ u.inv = 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · intro h
    exact Units.ext h.1

example (u : AddUnits ℕ) : u = 0 ↔ u.val = 0 ∧ u.neg = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · intro h
    exact AddUnits.ext h.1

example (n m : ℕ) (h : n * m = 1) (h' : m * n = 1) : ℕˣ := ⟨n, m, h, h'⟩
example (n m : ℕ) (h : n + m = 0) (h' : m + n = 0) : AddUnits ℕ := ⟨n, m, h, h'⟩

-- The forward direction accepts an arbitrary witness. The reverse constructs one.
example (n : ℕ) : IsUnit n ↔ ∃ m, n * m = 1 ∧ m * n = 1 := isUnit_iff_exists
example (n : ℕ) : IsAddUnit n ↔ ∃ m, n + m = 0 ∧ m + n = 0 := isAddUnit_iff_exists
example {n : ℕ} (h : n = 1) : n * 1 = 1 ∧ 1 * n = 1 := by simp [h]
example {n : ℕ} (h : n = 0) : n + 0 = 0 ∧ 0 + n = 0 := by simp [h]

#print axioms unitsEqOne
#print axioms addUnitsEqZero
#print axioms isUnitIff
#print axioms isAddUnitIff

end OmegaProofs.NatUnits
