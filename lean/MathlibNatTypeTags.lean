import Mathlib.Algebra.Group.Nat.TypeTags

namespace OmegaProofs.NatTypeTags

open Multiplicative

theorem toAddPow (x : Multiplicative ℕ) (n : ℕ) : (x ^ n).toAdd = x.toAdd * n :=
  Nat.toAdd_pow x n

theorem ofAddMul (a b : ℕ) : ofAdd (a * b) = ofAdd a ^ b := Nat.ofAdd_mul a b

-- The type tag and its conversions leave the carrier unchanged. Only its operations differ.
example : Multiplicative ℕ = ℕ := rfl
example (n : ℕ) : (ofAdd n).toAdd = n := rfl
example (x : Multiplicative ℕ) : ofAdd x.toAdd = x := rfl
example (x y : Multiplicative ℕ) : x * y = ofAdd (x.toAdd + y.toAdd) := rfl

example (x : Multiplicative ℕ) (n : ℕ) : ofAdd (n * x.toAdd) = x ^ n := rfl

#print axioms toAddPow
#print axioms ofAddMul

end OmegaProofs.NatTypeTags
