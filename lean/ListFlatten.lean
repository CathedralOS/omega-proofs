import Init.Data.List.Lemmas

namespace OmegaProofs

variable {α : Type u}

theorem flattenNil : ([] : List (List α)).flatten = [] :=
  List.flatten_nil

theorem flattenCons (row : List α) (rows : List (List α)) :
    (row :: rows).flatten = row ++ rows.flatten :=
  List.flatten_cons

theorem flattenSingleton (row : List α) : [row].flatten = row :=
  List.flatten_singleton

theorem flattenAppend (left right : List (List α)) :
    (left ++ right).flatten = left.flatten ++ right.flatten :=
  List.flatten_append

theorem flattenConcat (rows : List (List α)) (last : List α) :
    (rows ++ [last]).flatten = rows.flatten ++ last :=
  List.flatten_concat

private def mapFlatten : List (List (List α)) → List (List α)
  | [] => []
  | head :: tail => head.flatten :: mapFlatten tail

private theorem mapFlatten_eq_map (stacks : List (List (List α))) :
    mapFlatten stacks = stacks.map List.flatten := by
  induction stacks with
  | nil => rfl
  | cons head tail ih => simp only [mapFlatten, List.map_cons, ih]

theorem flattenFlatten (stacks : List (List (List α))) :
    stacks.flatten.flatten = (stacks.map List.flatten).flatten :=
  List.flatten_flatten

example (stacks : List (List (List α))) :
    stacks.flatten.flatten = (mapFlatten stacks).flatten := by
  rw [mapFlatten_eq_map, flattenFlatten]

end OmegaProofs

#print axioms OmegaProofs.flattenNil
#print axioms OmegaProofs.flattenCons
#print axioms OmegaProofs.flattenSingleton
#print axioms OmegaProofs.flattenAppend
#print axioms OmegaProofs.flattenConcat
#print axioms OmegaProofs.flattenFlatten
