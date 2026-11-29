import Init.Data.Sum

universe u v w x z

namespace OmegaProofs.SumEliminators

variable {A : Type u} {B : Type v} {C : Type w} {D : Type x} {R : Sort z}

theorem atLeft (f : A → R) (g : B → R) (a : A) :
    Sum.elim f g (.inl a) = f a := Sum.elim_inl f g a

theorem atRight (f : A → R) (g : B → R) (b : B) :
    Sum.elim f g (.inr b) = g b := Sum.elim_inr f g b

theorem afterMap (f : A → C) (g : B → D) (h : C → R) (i : D → R) (s : A ⊕ B) :
    Sum.elim h i (Sum.map f g s) = Sum.elim (h ∘ f) (i ∘ g) s := Sum.elim_map

-- A result in any Sort can be represented by data without losing the result.
-- This includes the case where both branches return proofs of a proposition.
private theorem observe_eq {p q : R} :
    (∀ (Y : Type z) (observe : R → Y), observe p = observe q) ↔ p = q :=
  ⟨fun h => congrArg PLift.down (h (PLift R) PLift.up), fun h _ observe => congrArg observe h⟩

-- Transport each data-result law back to its exact original result sort. The
-- projection commutes with Sum.elim on both constructors.
private theorem projectElim (f : A → R) (g : B → R) (s : A ⊕ B) :
    (Sum.elim (PLift.up ∘ f) (PLift.up ∘ g) s).down = Sum.elim f g s := by
  cases s <;> rfl

example (law : ∀ (T : Type z) (f : A → T) (g : B → T) (a : A),
      Sum.elim f g (.inl a) = f a) (f : A → R) (g : B → R) (a : A) :
    Sum.elim f g (.inl a) = f a :=
  congrArg PLift.down (law (PLift R) (PLift.up ∘ f) (PLift.up ∘ g) a)

example (law : ∀ (T : Type z) (f : A → T) (g : B → T) (b : B),
      Sum.elim f g (.inr b) = g b) (f : A → R) (g : B → R) (b : B) :
    Sum.elim f g (.inr b) = g b :=
  congrArg PLift.down (law (PLift R) (PLift.up ∘ f) (PLift.up ∘ g) b)

example (law : ∀ (T : Type z) (f : A → C) (g : B → D) (h : C → T) (i : D → T) (s : A ⊕ B),
      Sum.elim h i (Sum.map f g s) = Sum.elim (h ∘ f) (i ∘ g) s)
    (f : A → C) (g : B → D) (h : C → R) (i : D → R) (s : A ⊕ B) :
    Sum.elim h i (Sum.map f g s) = Sum.elim (h ∘ f) (i ∘ g) s :=
  (projectElim h i (Sum.map f g s)).symm.trans <|
    (congrArg PLift.down (law (PLift R) f g (PLift.up ∘ h) (PLift.up ∘ i) s)).trans
      (projectElim (h ∘ f) (i ∘ g) s)

#print axioms atLeft
#print axioms atRight
#print axioms afterMap

end OmegaProofs.SumEliminators
