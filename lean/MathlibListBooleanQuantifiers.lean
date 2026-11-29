import Mathlib.Data.Bool.AllAny

namespace OmegaProofs.ListBooleanQuantifiers

universe u
variable {A : Type u}

theorem allForall : ∀ {p : A → Prop} [DecidablePred p] {xs : List A},
    (xs.all fun a => decide (p a)) ↔ ∀ a ∈ xs, p a := @List.all_iff_forall_prop A
theorem anyExists : ∀ {p : A → Prop} [DecidablePred p] {xs : List A},
    (xs.any fun a => decide (p a)) ↔ ∃ a ∈ xs, p a := @List.any_iff_exists_prop A
theorem anyOfMember : ∀ {xs : List A} {a : A} {p : A → Bool}, a ∈ xs → p a → xs.any p :=
  @List.any_of_mem A

-- Each decision is attached to the very element it tested; equal elements may occur repeatedly.
private def labels (p : A → Bool) (xs : List A) := xs.map fun a => (a, p a)

private theorem labeled_member (p : A → Bool) (xs : List A) (a : A) (b : Bool) :
    (a,b) ∈ labels p xs ↔ a ∈ xs ∧ p a = b := by
  simp only [labels, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, h⟩
    exact ⟨hx, h⟩
  · rintro ⟨ha, h⟩
    exact ⟨a, ha, rfl, h⟩

example (p : A → Bool) (xs : List A) :
    (labels p xs).map Prod.fst = xs ∧
    (labels p xs).any Prod.snd = xs.any p ∧ (labels p xs).all Prod.snd = xs.all p := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨h, j, k⟩ := ih
    simp only [labels, List.map_cons, List.any_cons, List.all_cons] at *
    exact ⟨congrArg (List.cons a) h, congrArg (fun b => p a || b) j, congrArg (fun b => p a && b) k⟩

-- A selected position is exactly a prefix, its element, and the untouched suffix.
example {xs : List (A × Bool)} {p : A × Bool} :
    p ∈ xs ↔ ∃ before after, xs = before ++ p :: after := List.mem_iff_append

example (p : A → Prop) [DecidablePred p] (xs : List A) :
    (∃ a ∈ xs, p a) ↔ ∃ a, (a,true) ∈ labels (fun x => decide (p x)) xs := by
  simp only [labeled_member, decide_eq_true_eq]
example (p : A → Prop) [DecidablePred p] (xs : List A) :
    (∀ a ∈ xs, p a) ↔ ¬ ∃ a, (a,false) ∈ labels (fun x => decide (p x)) xs := by
  simp [labeled_member]
example {p : A → Bool} {xs : List A} {a : A} (member : a ∈ xs) (hit : p a) :
    (a,true) ∈ labels p xs := (labeled_member p xs a true).mpr ⟨member,hit⟩

#print axioms allForall
#print axioms anyExists
#print axioms anyOfMember
end OmegaProofs.ListBooleanQuantifiers
