import Init.Data.Option.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Option/Basic.lean#L123-L124
-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Option/Basic.lean#L445-L446
-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Option/Lemmas.lean

namespace OmegaProofs.OptionConsumers

theorem bind_none {α : Type u} {β : Type v} (f : α → Option β) : (none : Option α).bind f = none := Option.bind_none f

#print axioms bind_none

theorem bind_some {α : Type u} {β : Type v} (a : α) (f : α → Option β) : (some a).bind f = f a := Option.bind_some a f

#print axioms bind_some

theorem bind_fun_some {α : Type u} (x : Option α) : x.bind some = x := Option.bind_fun_some x

#print axioms bind_fun_some

theorem bind_fun_none {α : Type u} {β : Type v} (x : Option α) : x.bind (fun _ => (none : Option β)) = none := Option.bind_fun_none x

#print axioms bind_fun_none

theorem bind_assoc {α : Type u} {β : Type v} {γ : Type w} (x : Option α) (f : α → Option β) (g : β → Option γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := Option.bind_assoc x f g

#print axioms bind_assoc

theorem join_none {α : Type u} : (none : Option (Option α)).join = none := Option.join_none

#print axioms join_none

theorem join_some {α : Type u} (x : Option α) : (some x).join = x := Option.join_some

#print axioms join_some

theorem map_eq_bind {α : Type u} {β : Type v} (x : Option α) (f : α → β) : x.map f = x.bind (some ∘ f) := Option.map_eq_bind

#print axioms map_eq_bind

theorem bind_map {α : Type u} {β : Type v} {γ : Type w} (x : Option α) (f : α → β) (g : β → Option γ) :
    (x.map f).bind g = x.bind (g ∘ f) := Option.bind_map

#print axioms bind_map

theorem map_bind {α : Type u} {β : Type v} {γ : Type w} (x : Option α) (f : α → Option β) (g : β → γ) :
    (x.bind f).map g = x.bind (Option.map g ∘ f) := Option.map_bind

#print axioms map_bind

theorem bind_join {α : Type u} {β : Type v} (x : Option (Option α)) (f : α → Option β) :
    x.join.bind f = x.bind (fun inner => inner.bind f) := Option.bind_join

#print axioms bind_join

theorem join_map_eq_map_join {α : Type u} {β : Type v} (x : Option (Option α)) (f : α → β) :
    (x.map (Option.map f)).join = x.join.map f := Option.join_map_eq_map_join

#print axioms join_map_eq_map_join

theorem join_join {α : Type u} (x : Option (Option (Option α))) :
    x.join.join = (x.map Option.join).join := Option.join_join

#print axioms join_join

theorem bind_map_comm {α : Type u} {β : Type v} (x : Option (Option α)) (f : α → β) :
    x.bind (Option.map f) = (x.map (Option.map f)).bind id := Option.bind_map_comm

#print axioms bind_map_comm

end OmegaProofs.OptionConsumers
