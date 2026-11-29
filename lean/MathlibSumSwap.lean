import Mathlib.Data.Sum.Basic

universe u v

namespace OmegaProofs.MathlibSumSwap

variable {A : Type u} {B : Type v}

theorem leftInverse : Function.LeftInverse (@Sum.swap B A) (@Sum.swap A B) :=
  Sum.swap_leftInverse

theorem rightInverse : Function.RightInverse (@Sum.swap A B) (@Sum.swap B A) :=
  Sum.swap_rightInverse

example (s : A ⊕ B) : s.swap.swap = s := leftInverse s
example (s : A ⊕ B) : s.swap.swap = s := rightInverse s

#print axioms leftInverse
#print axioms rightInverse

end OmegaProofs.MathlibSumSwap
