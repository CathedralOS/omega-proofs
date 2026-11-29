import Init.Data.Option.Lemmas

universe u v

namespace OmegaProofs.OptionFallback

variable {A : Type u} {B : Type v}

theorem some_or (a : A) (y : Option A) :
    (some a).or y = some a := by apply Option.some_or

theorem none_or (y : Option A) :
    (none : Option A).or y = y := by apply Option.none_or

theorem or_some (x : Option A) (a : A) :
    x.or (some a) = some (x.getD a) := by apply Option.or_some

theorem or_none (x : Option A) :
    x.or none = x := by apply Option.or_none

theorem or_self (x : Option A) :
    x.or x = x := by apply Option.or_self

theorem or_assoc (x y z : Option A) :
    (x.or y).or z = x.or (y.or z) := by apply Option.or_assoc

theorem map_or (x y : Option A) (f : A → B) :
    (x.or y).map f = (x.map f).or (y.map f) := by apply Option.map_or

theorem getD_none (a : A) :
    (none : Option A).getD a = a := by apply Option.getD_none

theorem getD_some (a b : A) :
    (some a).getD b = a := by apply Option.getD_some

theorem getD_or (x y : Option A) (a : A) :
    (x.or y).getD a = x.getD (y.getD a) := by apply Option.getD_or

theorem getD_map (x : Option A) (f : A → B) (a : A) :
    (x.map f).getD (f a) = f (x.getD a) := by apply Option.getD_map

theorem getD_join (x : Option (Option A)) (a : A) :
    x.join.getD a = (x.getD (some a)).getD a := by apply Option.getD_join

-- Four source laws compare their outputs after every observation of that output
-- type. Instantiating the observation with the identity recovers the equation.
private theorem observe_iff {T : Type u} (x y : T) :
    (∀ observe : T → T, observe x = observe y) ↔ x = y :=
  ⟨fun h => h id, fun h observe => congrArg observe h⟩

#print axioms some_or
#print axioms none_or
#print axioms or_some
#print axioms or_none
#print axioms or_self
#print axioms or_assoc
#print axioms map_or
#print axioms getD_none
#print axioms getD_some
#print axioms getD_or
#print axioms getD_map
#print axioms getD_join

end OmegaProofs.OptionFallback
