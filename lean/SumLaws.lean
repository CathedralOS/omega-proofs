import Init.Data.Sum

universe u v w x y z

namespace OmegaProofs.SumLaws

variable {A : Type u} {B : Type v} {C : Type w} {D : Type x} {E : Type y} {F : Type z}

theorem swapInl (a : A) : (Sum.inl a : A ⊕ B).swap = Sum.inr a := Sum.swap_inl

theorem swapInr (b : B) : (Sum.inr b : A ⊕ B).swap = Sum.inl b := Sum.swap_inr

theorem mapInl (a : A) (f : A → C) (g : B → D) :
    Sum.map f g (Sum.inl a) = Sum.inl (f a) := Sum.map_inl f g a

theorem mapInr (b : B) (f : A → C) (g : B → D) :
    Sum.map f g (Sum.inr b) = Sum.inr (g b) := Sum.map_inr f g b

theorem swapSwap (s : A ⊕ B) : s.swap.swap = s := Sum.swap_swap s

theorem mapMap (s : A ⊕ B) (f : A → C) (g : B → D) (h : C → E) (i : D → F) :
    Sum.map h i (Sum.map f g s) = Sum.map (h ∘ f) (i ∘ g) s :=
  Sum.map_map h i f g s

#print axioms swapInl
#print axioms swapInr
#print axioms mapInl
#print axioms mapInr
#print axioms swapSwap
#print axioms mapMap

end OmegaProofs.SumLaws
