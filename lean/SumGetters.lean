import Init.Data.Sum

universe u v

namespace OmegaProofs.SumGetters

variable {A : Type u} {B : Type v}

theorem leftInl (a : A) : (Sum.inl a : A ⊕ B).getLeft? = some a := Sum.getLeft?_inl
theorem leftInr (b : B) : (Sum.inr b : A ⊕ B).getLeft? = none := Sum.getLeft?_inr
theorem rightInl (a : A) : (Sum.inl a : A ⊕ B).getRight? = none := Sum.getRight?_inl
theorem rightInr (b : B) : (Sum.inr b : A ⊕ B).getRight? = some b := Sum.getRight?_inr

theorem leftSwap (s : A ⊕ B) : s.swap.getLeft? = s.getRight? := Sum.getLeft?_swap s
theorem rightSwap (s : A ⊕ B) : s.swap.getRight? = s.getLeft? := Sum.getRight?_swap s

#print axioms leftInl
#print axioms leftInr
#print axioms rightInl
#print axioms rightInr
#print axioms leftSwap
#print axioms rightSwap

end OmegaProofs.SumGetters
