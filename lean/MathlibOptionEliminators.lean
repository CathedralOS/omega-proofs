import Mathlib.Data.Option.Defs

universe u v

namespace OmegaProofs.OptionEliminators

variable {A : Type u} {B : Type v}

theorem atNone (b : B) (f : A → B) : Option.elim' b f none = b := Option.elim'_none b f

theorem atSome {a : A} (b : B) (f : A → B) : Option.elim' b f (some a) = f a :=
  Option.elim'_some b f

theorem noneSome (f : Option A → B) : Option.elim' (f none) (f ∘ some) = f :=
  Option.elim'_none_some f

theorem eqElim (b : B) (f : A → B) (a : Option A) : Option.elim' b f a = Option.elim a b f :=
  Option.elim'_eq_elim b f a

-- The source establishes equality of the two functions at every possible input.
example (f : Option A → B) : Option.elim' (f none) (f ∘ some) = f ↔
    ∀ x : Option A, Option.elim' (f none) (fun a => f (some a)) x = f x :=
  ⟨fun h x => congrFun h x, fun h => funext h⟩

#print axioms atNone
#print axioms atSome
#print axioms noneSome
#print axioms eqElim

end OmegaProofs.OptionEliminators
