import Mathlib.Algebra.Group.Basic

-- https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semigroup.lean#L166-L167
theorem OmegaProofs.mathlibMulAssoc {G : Type u} [Semigroup G] (a b c : G) :
    a * b * c = a * (b * c) := mul_assoc a b c

-- https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L117-L118
theorem OmegaProofs.mathlibMulLeftComm {G : Type u} [CommSemigroup G] (a b c : G) :
    a * (b * c) = b * (a * c) := mul_left_comm a b c

example : 2 * 3 * 5 ≠ 2 * (2 * 5) := by decide
example : 2 * (3 * 5) ≠ 3 * (3 * 5) := by decide

#print axioms OmegaProofs.mathlibMulAssoc
#print axioms OmegaProofs.mathlibMulLeftComm

variable {G : Type u} [CommSemigroup G]

theorem OmegaProofs.mulRightComm (a b c : G) : a * b * c = a * c * b := mul_right_comm a b c

theorem OmegaProofs.mulRotate (a b c : G) : a * b * c = b * c * a := mul_rotate a b c

theorem OmegaProofs.mulRotateRight (a b c : G) : a * (b * c) = b * (c * a) := mul_rotate' a b c

theorem OmegaProofs.mulMulMulCommLeft (a b c d : G) : a * b * c * d = a * c * b * d :=
  mul_mul_mul_comm' a b c d

#print axioms OmegaProofs.mulRightComm
#print axioms OmegaProofs.mulRotate
#print axioms OmegaProofs.mulRotateRight
#print axioms OmegaProofs.mulMulMulCommLeft

namespace OmegaProofs
section
local instance : CommSemigroup Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc
  mul_comm := Bool.and_comm

theorem andMulLeftComm (a b c : Bool) : (a && (b && c)) = (b && (a && c)) :=
  mul_left_comm a b c

#print axioms andMulLeftComm
end

example : (fun a _ : Bool => a) false true ≠ (fun a _ : Bool => a) true false := by decide
end OmegaProofs
