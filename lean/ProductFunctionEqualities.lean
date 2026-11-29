import Init.Data.Prod
import Init.Data.Function

universe u v w x y z
namespace OmegaProofs.ProductFunctions

variable {A : Type u} {B : Type v} {C : Type w} {D : Type x} {E : Type y} {F : Type z}

theorem map_id : Prod.map (@id A) (@id B) = id := Prod.map_id
theorem map_id' : Prod.map (fun a : A => a) (fun b : B => b) = fun p => p := Prod.map_id'
theorem swap_swap_eq : Prod.swap ∘ Prod.swap = @id (A × B) := Prod.swap_swap_eq
theorem map_comp_map (f : A → C) (g : B → D) (h : C → E) (i : D → F) :
    Prod.map h i ∘ Prod.map f g = Prod.map (h ∘ f) (i ∘ g) := Prod.map_comp_map f g h i
theorem map_comp_swap (f : A → C) (g : B → D) :
    Prod.map f g ∘ Prod.swap = Prod.swap ∘ Prod.map g f := Prod.map_comp_swap f g

-- Passing the two coordinates separately preserves and reflects equality of the original functions.
private theorem curry_eq {f g : A × B → C} :
    f = g ↔ Function.curry f = Function.curry g := by
  constructor
  · intro h; cases h; rfl
  · intro h
    funext ⟨a, b⟩
    exact congrFun (congrFun h a) b

-- A proof valid for every reflexive relation in particular proves ordinary equality.
private theorem all_reflexive {T : Type u} (x y : T) :
    (∀ (eq : T → T → Prop), (∀ a, eq a a) → eq x y) ↔ x = y := by
  constructor
  · intro h; exact h Eq (fun _ => rfl)
  · rintro rfl eq refl; exact refl x

-- Replacing a whole function by a constant changes its value at this pair.
private theorem differs_from_constant {f : Bool → Bool → Bool × Bool} {v w : Bool × Bool}
    (atPair : f false true = v) (different : v ≠ w) : f ≠ fun _ _ => w := by
  intro h
  exact different (atPair.symm.trans (congrFun (congrFun h false) true))

example : Function.curry (Prod.map id id : Bool × Bool → Bool × Bool) ≠ fun _ _ => (true, false) :=
  differs_from_constant rfl (by decide)
example : Function.curry (Prod.swap ∘ Prod.swap : Bool × Bool → Bool × Bool) ≠ fun _ _ => (true, false) :=
  differs_from_constant rfl (by decide)
example : Function.curry (Prod.map id id ∘ Prod.map id id : Bool × Bool → Bool × Bool) ≠ fun _ _ => (true, false) :=
  differs_from_constant rfl (by decide)
example : Function.curry (Prod.map id id ∘ Prod.swap : Bool × Bool → Bool × Bool) ≠ fun _ _ => (false, true) :=
  differs_from_constant rfl (by decide)

end OmegaProofs.ProductFunctions

#print axioms OmegaProofs.ProductFunctions.map_id
#print axioms OmegaProofs.ProductFunctions.map_id'
#print axioms OmegaProofs.ProductFunctions.swap_swap_eq
#print axioms OmegaProofs.ProductFunctions.map_comp_map
#print axioms OmegaProofs.ProductFunctions.map_comp_swap
