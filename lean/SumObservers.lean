import Init.Data.Sum

universe u v w x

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


variable {C : Type w} {D : Type x}

theorem leftMap (f : A → C) (g : B → D) (s : A ⊕ B) :
    (s.map f g).isLeft = s.isLeft := Sum.isLeft_map f g s

theorem rightMap (f : A → C) (g : B → D) (s : A ⊕ B) :
    (s.map f g).isRight = s.isRight := Sum.isRight_map f g s

theorem getLeftMap (f : A → C) (g : B → D) (s : A ⊕ B) :
    (s.map f g).getLeft? = s.getLeft?.map f := Sum.getLeft?_map f g s

theorem getRightMap (f : A → C) (g : B → D) (s : A ⊕ B) :
    (s.map f g).getRight? = s.getRight?.map g := Sum.getRight?_map f g s

#print axioms leftMap
#print axioms rightMap
#print axioms getLeftMap
#print axioms getRightMap

end OmegaProofs.SumObservers
