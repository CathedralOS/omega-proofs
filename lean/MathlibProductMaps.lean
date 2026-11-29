import Mathlib.Data.Prod.Basic

universe u v w x

namespace OmegaProofs.MathlibProductMaps

variable {A : Type u} {B : Type v} {C : Type w} {D : Type x}

theorem mapApplyPair (p : A × B) (f : A → C) (g : B → D) :
    Prod.map f g p = (f p.1, g p.2) := Prod.map_apply' f g p

theorem swapMap (f : A → A) (g : B → B) :
    Function.Semiconj Prod.swap (Prod.map f g) (Prod.map g f) :=
  Function.Semiconj.swap_map f g

example (p : A × B) (f : A → A) (g : B → B) :
    (Prod.map f g p).swap = Prod.map g f p.swap := swapMap f g p

theorem swapLeftInverse : Function.LeftInverse (@Prod.swap B A) (@Prod.swap A B) :=
  Prod.swap_leftInverse

theorem swapRightInverse : Function.RightInverse (@Prod.swap A B) (@Prod.swap B A) :=
  Prod.swap_rightInverse

example (p : A × B) : p.swap.swap = p := swapLeftInverse p
example (p : A × B) : p.swap.swap = p := swapRightInverse p

#print axioms mapApplyPair
#print axioms swapMap
#print axioms swapLeftInverse
#print axioms swapRightInverse

end OmegaProofs.MathlibProductMaps
