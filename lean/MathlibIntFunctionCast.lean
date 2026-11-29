import Mathlib.Data.Int.Cast.Pi

namespace OmegaProofs.IntFunctionCast

universe u v w
variable {I : Type u} {P : I → Type v} [∀ i, IntCast (P i)]

theorem applyCast (n : ℤ) (i : I) : (n : ∀ i, P i) i = (n : P i) := Pi.intCast_apply n i
theorem definition (n : ℤ) : (n : ∀ i, P i) = (fun i => (n : P i)) := Pi.intCast_def n
set_option linter.auxLemma false in
theorem reverseDefinition (n : ℤ) : (fun i => (n : P i)) = (n : ∀ i, P i) := Pi.intCast_def._simp_1 n
theorem sumCast {A : Type u} {B : Type v} {C : Type w} [IntCast C] (n : ℤ) :
    Sum.elim (n : A → C) (n : B → C) = (n : Sum A B → C) := Sum.elim_intCast_intCast n

-- The target function may have a different fiber, with a different cast, at every index.
example (n : ℤ) : (n : ∀ i, P i) = (fun i => (n : P i)) := rfl

-- These elimination and extensionality principles hold on every sum and codomain.
example {A : Type u} {B : Type v} (Q : Sum A B → Prop)
    (left : ∀ a, Q (.inl a)) (right : ∀ b, Q (.inr b)) : ∀ s, Q s := Sum.rec left right
example {A : Type u} {B : Type v} {C : Type w} (f g : Sum A B → C)
    (left : ∀ a, f (.inl a) = g (.inl a)) (right : ∀ b, f (.inr b) = g (.inr b)) :
    ∀ x, f x = g x := Sum.rec left right
example {A : Type u} {B : Type v} {C : Type w} (f g : Sum A B → C)
    (same : ∀ s, f s = g s) : f = g := funext same

#print axioms applyCast
#print axioms definition
#print axioms reverseDefinition
#print axioms sumCast

end OmegaProofs.IntFunctionCast
