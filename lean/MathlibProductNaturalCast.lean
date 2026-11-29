import Mathlib.Data.Nat.Cast.Prod

namespace OmegaProofs.ProductNaturalCast

universe u v
variable {A : Type u} {B : Type v} [AddMonoidWithOne A] [AddMonoidWithOne B]

theorem first (n : ℕ) : ((n : A × B)).1 = (n : A) := Prod.fst_natCast n
theorem second (n : ℕ) : ((n : A × B)).2 = (n : B) := Prod.snd_natCast n
theorem firstNumeral (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : A × B).1 = (ofNat(n) : A) := Prod.fst_ofNat n
theorem secondNumeral (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : A × B).2 = (ofNat(n) : B) := Prod.snd_ofNat n

set_option linter.auxLemma false in
theorem zeroCast : (((0 : ℕ) : A), ((0 : ℕ) : B)) = (0 : A × B) := Prod.instAddMonoidWithOne._proof_1
set_option linter.auxLemma false in
theorem successorCast (n : ℕ) : (((n + 1 : ℕ) : A), ((n + 1 : ℕ) : B)) =
    ((n : A), (n : B)) + 1 := Prod.instAddMonoidWithOne._proof_2 n

-- The paired cast uses the two actual component casts. Product operations act coordinatewise.
example (n : ℕ) : (n : A × B) = ((n : A), (n : B)) := rfl
example (a : A) (b : B) : (a,b) + (1 : A × B) = (a+1,b+1) := rfl
example : (0 : A × B) = ((0 : A), (0 : B)) := rfl
example (n : ℕ) : (((n + 1 : ℕ) : A) = (n : A) + 1) ∧ (((n + 1 : ℕ) : B) = (n : B) + 1) :=
  ⟨Nat.cast_succ n, Nat.cast_succ n⟩
example {a x : A} {b y : B} : a = x → b = y → (a,b) = (x,y) := fun h k => Prod.ext h k

-- Every numeral covered by the two OfNat declarations is the second successor of a natural.
example (n : ℕ) [h : n.AtLeastTwo] : ∃ k : ℕ, n = k.succ.succ := by
  obtain ⟨hn⟩ := h
  exact ⟨n - 2, by omega⟩
example (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : A) = (n : A) := rfl

#print axioms first
#print axioms second
#print axioms firstNumeral
#print axioms secondNumeral
#print axioms zeroCast
#print axioms successorCast

end OmegaProofs.ProductNaturalCast
