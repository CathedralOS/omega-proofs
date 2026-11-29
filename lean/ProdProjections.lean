import Init.Data.Prod

namespace OmegaProofs.ProductProjections

universe u v w x

theorem fstSwap {A : Type u} {B : Type v} (p : A × B) :
    p.swap.1 = p.2 := Prod.fst_swap

theorem sndSwap {A : Type u} {B : Type v} (p : A × B) :
    p.swap.2 = p.1 := Prod.snd_swap

theorem mapFst {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    (f : A → C) (g : B → D) (p : A × B) :
    (Prod.map f g p).1 = f p.1 := Prod.map_fst f g p

theorem mapSnd {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    (f : A → C) (g : B → D) (p : A × B) :
    (Prod.map f g p).2 = g p.2 := Prod.map_snd f g p

-- Boolean negation witnesses the difference introduced by each arbitrary-function control.
example (p : Bool × Bool) :
    p.swap.1 ≠ !p.2 ∧ p.swap.2 ≠ !p.1 ∧
    (Prod.map id Bool.not p).1 ≠ !(id p.1) ∧
    (Prod.map id Bool.not p).2 ≠ !(Bool.not p.2) := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> decide

#print axioms fstSwap
#print axioms sndSwap
#print axioms mapFst
#print axioms mapSnd

end OmegaProofs.ProductProjections
