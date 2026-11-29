import Init.Data.Order.Classes

namespace OmegaProofs.StdPreorder

universe u

theorem reflexivity {α : Type u} [LE α] [Std.IsPreorder α] (a : α) :
    a ≤ a := Std.IsPreorder.le_refl a

theorem transitivity {α : Type u} [LE α] [Std.IsPreorder α] (a b c : α)
    (ab : a ≤ b) (bc : b ≤ c) : a ≤ c := Std.IsPreorder.le_trans a b c ab bc

-- This is the source encoding of the two proof fields, with a strict proposition
-- selected by the caller. These directions exhibit the same preorder evidence.
example {α : Type u} [LE α] :
    Std.IsPreorder α ↔
      (∀ q : Prop, ((∀ x : α, x ≤ x) →
        (∀ x y z : α, x ≤ y → y ≤ z → x ≤ z) → q) → q) := by
  constructor
  · intro order q select
    exact select order.le_refl order.le_trans
  · intro order
    exact ⟨fun x => order (x ≤ x) (fun refl _ => refl x),
      fun x y z xy yz => order (x ≤ z) (fun _ trans => trans x y z xy yz)⟩

-- The reversed and unconstrained endpoints fail even for the ordinary natural order.
example : (0 : Nat) ≤ 1 ∧ (1 : Nat) ≤ 2 ∧ ¬ (2 : Nat) ≤ 0 := by decide
example : (1 : Nat) ≤ 2 ∧ (0 : Nat) ≤ 2 ∧ ¬ (1 : Nat) ≤ 0 := by decide

#print axioms reflexivity
#print axioms transitivity

end OmegaProofs.StdPreorder
