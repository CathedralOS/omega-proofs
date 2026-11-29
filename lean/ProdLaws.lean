import Init.Data.Prod

universe u v w x y z

namespace OmegaProofs
namespace Products

variable {A : Type u} {B : Type v} {C : Type w} {D : Type x} {E : Type y} {F : Type z}

theorem eta (p : A × B) : (p.1, p.2) = p := Prod.eta p

theorem swap_swap (p : A × B) : p.swap.swap = p := Prod.swap_swap p

theorem swap_prod_mk (a : A) (b : B) : (a, b).swap = (b, a) := Prod.swap_prod_mk

theorem map_apply (a : A) (b : B) (f : A → C) (g : B → D) :
    Prod.map f g (a, b) = (f a, g b) := Prod.map_apply f g a b

theorem map_map (p : A × B) (f : A → C) (g : B → D) (h : C → E) (i : D → F) :
    Prod.map h i (Prod.map f g p) = Prod.map (h ∘ f) (i ∘ g) p :=
  Prod.map_map f g h i p

end Products
end OmegaProofs

-- Record the upstream universe parameters and the complete function types in each receipt.
section
set_option pp.universes true
#check @Prod.eta
#check @Prod.swap_swap
#check @Prod.swap_prod_mk
#check @Prod.map_apply
#check @Prod.map_map
end

#print axioms OmegaProofs.Products.eta
#print axioms OmegaProofs.Products.swap_swap
#print axioms OmegaProofs.Products.swap_prod_mk
#print axioms OmegaProofs.Products.map_apply
#print axioms OmegaProofs.Products.map_map
