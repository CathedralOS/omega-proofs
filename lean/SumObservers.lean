import Init.Data.Sum

universe u v

namespace OmegaProofs.SumObservers

variable {A : Type u} {B : Type v}

theorem leftInl (a : A) : (Sum.inl a : A ⊕ B).isLeft = true := Sum.isLeft_inl
theorem leftInr (b : B) : (Sum.inr b : A ⊕ B).isLeft = false := Sum.isLeft_inr
theorem leftSwap (s : A ⊕ B) : s.swap.isLeft = s.isRight := Sum.isLeft_swap s
theorem rightInl (a : A) : (Sum.inl a : A ⊕ B).isRight = false := Sum.isRight_inl
theorem rightInr (b : B) : (Sum.inr b : A ⊕ B).isRight = true := Sum.isRight_inr
theorem rightSwap (s : A ⊕ B) : s.swap.isRight = s.isLeft := Sum.isRight_swap s

#print axioms leftInl
#print axioms leftInr
#print axioms leftSwap
#print axioms rightInl
#print axioms rightInr
#print axioms rightSwap

end OmegaProofs.SumObservers
