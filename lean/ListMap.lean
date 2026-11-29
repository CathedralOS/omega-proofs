import Init.Data.List.Lemmas

-- Sources: Init.Data.List.Basic and Init.Data.List.Lemmas in Lean 611c117bfaf7.
namespace OmegaProofs.ListMap
universe u v w
theorem map_nil {A : Type u} {B : Type v} (f : A → B) : List.map f [] = [] := List.map_nil
theorem map_cons {A : Type u} {B : Type v} (f : A → B) (h : A) (t : List A) :
    List.map f (h :: t) = f h :: List.map f t := List.map_cons
theorem map_append {A : Type u} {B : Type v} (f : A → B) (xs ys : List A) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := List.map_append
theorem map_id {A : Type u} (xs : List A) : xs.map id = xs := List.map_id xs
theorem map_map {A : Type u} {B : Type v} {C : Type w} (f : A → B) (g : B → C) (xs : List A) :
    (xs.map f).map g = xs.map (g ∘ f) := List.map_map

theorem mapSingleton {A : Type u} {B : Type v} (f : A → B) (a : A) :
    [a].map f = [f a] := List.map_singleton

theorem headMap {A : Type u} {B : Type v} (f : A → B) (xs : List A) :
    (xs.map f).head? = xs.head?.map f := List.head?_map

theorem mapTailOptional {A : Type u} {B : Type v} (f : A → B) (xs : List A) :
    xs.tail?.map (List.map f) = (xs.map f).tail? := List.map_tail?

theorem mapTail {A : Type u} {B : Type v} (f : A → B) (xs : List A) :
    (xs.tail).map f = (xs.map f).tail := List.map_tail

theorem mapConcat {A : Type u} {B : Type v} (f : A → B) (a : A) (xs : List A) :
    (xs.concat a).map f = (xs.map f).concat (f a) := List.map_concat

#print axioms mapSingleton
#print axioms headMap
#print axioms mapTailOptional
#print axioms mapTail
#print axioms mapConcat
#print axioms map_nil
#print axioms map_cons
#print axioms map_append
#print axioms map_id
#print axioms map_map
end OmegaProofs.ListMap
