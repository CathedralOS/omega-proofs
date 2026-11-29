import Mathlib.Data.List.Fold

namespace OmegaProofs.ListFoldDuality

universe u v w
variable {A : Type u} {B : Type v}
variable {xs : List A} {a : A} {b : B} {left : B → A → B} {right : A → B → B}

theorem reverse : xs.foldl (flip List.cons) [] = xs.reverse := List.foldl_cons_nil
theorem leftCons [RightCommutative left] : (a :: xs).foldl left b = left (xs.foldl left b) a :=
  List.foldl_cons_eq_apply_foldl
theorem rightCons [LeftCommutative right] : (a :: xs).foldr right b = xs.foldr right (right a b) :=
  List.foldr_cons_eq_foldr_apply
theorem associative {f : A → A → A} [Std.Associative f] {x y : A} :
    f (xs.foldl f x) y = f x (xs.foldr f y) := List.foldl1_eq_foldr1
theorem central {f : A → A → A} [Std.Associative f] (h : ∀ x, f a x = f x a) :
    xs.foldl f a = xs.foldr f a := List.foldl_eq_foldr_of_commute h
theorem commutative {f : A → A → A} [Std.Commutative f] [Std.Associative f] :
    xs.foldl f a = xs.foldr f a := List.foldl_eq_foldr
theorem leftFlipped [LeftCommutative right] : xs.foldl (flip right) b = xs.foldr right b :=
  List.foldl_flip_eq_foldr
theorem rightFlipped [RightCommutative left] : xs.foldr (flip left) b = xs.foldl left b :=
  List.foldr_flip_eq_foldl

-- A suffix denotes its action on any incoming accumulator, including those changed by preceding steps.
private def suffix (f : B → A → B) : List A → B → B
  | [] => id
  | h :: t => fun b => suffix f t (f b h)
private theorem suffix_eq (f : B → A → B) (xs : List A) (b : B) : suffix f xs b = xs.foldl f b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x t ih => exact ih (f b x)

private def reverseFrom : List A → List A → List A
  | [] => id
  | h :: t => fun xs => reverseFrom t (h :: xs)
example (xs b : List A) : reverseFrom xs b = List.reverseAux xs b := by
  induction xs generalizing b with
  | nil => rfl
  | cons h t ih => exact ih (h :: b)
example (xs : List A) : List.reverseAux xs [] = xs.reverse := rfl

-- List induction and equality transport are available at arbitrary universes.
noncomputable example (P : List A → Type w) (base : P []) (step : ∀ h t, P t → P (h::t)) : (xs : List A) → P xs :=
  List.rec base step
example (x y : A) : Nonempty (PLift (x = y)) ↔ x = y := ⟨fun ⟨h⟩ => h.down, fun h => ⟨⟨h⟩⟩⟩
example (f : A → B) {x y : A} (h : PLift (x = y)) : PLift (f x = f y) := ⟨congrArg f h.down⟩
example {x y z : A} (h : PLift (x = y)) (k : PLift (y = z)) : PLift (x = z) := ⟨h.down.trans k.down⟩

-- Concrete operations distinguish the hypotheses that the negative programs remove.
example : ([0, 1] : List Nat).reverse ≠ [0, 1] := by decide
example : let f := fun a b : Nat => a - b; f ([2].foldl f 5) 1 ≠ f 5 ([2].foldr f 1) := by decide
example : let f := fun a b : Nat => (a+b)/2; [0,2].foldl f 0 ≠ [0,2].foldr f 0 := by decide
example (a b : Nat) : (a+b)/2 = (b+a)/2 := by rw [Nat.add_comm]
example : ([[1]] : List (List Nat)).foldl List.append [0] ≠ [[1]].foldr List.append [0] := by decide
example : let f := fun (xs : List Nat) x => xs ++ [x]; [0,1].foldl f [] ≠ f ([1].foldl f []) 0 := by decide
example : ([0,1] : List Nat).foldr List.cons [] ≠ [1].foldr List.cons [0] := by decide

#print axioms reverse
#print axioms leftCons
#print axioms rightCons
#print axioms associative
#print axioms central
#print axioms commutative
#print axioms leftFlipped
#print axioms rightFlipped

end OmegaProofs.ListFoldDuality
