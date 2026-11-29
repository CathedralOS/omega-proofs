import Init.Data.Option.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Option/Lemmas.lean#L336-L338
theorem OmegaProofs.optionMapMap {α : Type u} {β : Type v} {γ : Type w}
    (h : β → γ) (g : α → β) (x : Option α) :
    (x.map g).map h = x.map (h ∘ g) := Option.map_map h g x

#print axioms OmegaProofs.optionMapMap

-- Omega introduces the two functions after the constructor case split.
example {α : Type u} {β : Type v} {γ : Type w} :
    (∀ (x : Option α) (g : α → β) (h : β → γ),
      (x.map g).map h = x.map (h ∘ g)) ↔
    (∀ (h : β → γ) (g : α → β) (x : Option α),
      (x.map g).map h = x.map (h ∘ g)) :=
  ⟨fun law h g x => law x g h, fun law x g h => law h g x⟩

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Option/Basic.lean#L55-L56
theorem OmegaProofs.optionMapNone {α : Type u} {β : Type v} (f : α → β) :
    (none : Option α).map f = none := Option.map_none f

theorem OmegaProofs.optionMapSome {α : Type u} {β : Type v} (a : α) (f : α → β) :
    (some a).map f = some (f a) := Option.map_some a f

#print axioms OmegaProofs.optionMapNone
#print axioms OmegaProofs.optionMapSome

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Option/Lemmas.lean#L313
theorem OmegaProofs.optionMapIdApply {α : Type u} {x : Option α} :
    Option.map (id : α → α) x = x := Option.map_id_apply

#print axioms OmegaProofs.optionMapIdApply
