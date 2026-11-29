import Child

namespace Omega.IndexTyping.ChildExample
open Omega.Dependent Omega.IndexTyping.Cursor Omega.IndexTyping.Selection Omega.IndexTyping.Child

private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev family : Tm n := .pi U (.pi U (.pi (.var 0) U))
private abbrev familyApp (f p x v : Tm n) := Tm.app (.app (.app f p) x) v
private abbrev signature : Ctx 1 := .ext .empty family
private abbrev beforeChild : Ctx 3 := .ext (.ext signature U) (.var 0)
private abbrev insideChild : Ctx 5 := .ext (.ext beforeChild U) (.var 0)

-- The constructor declares a shared P : Type, an ordinary field a : P,
-- and a child (X : Type) → (v : X) → F P X ((fun w : X => w) v).
-- In the child's result P is three binders back, and X is one binder back.
private abbrev lastIndex : Tm 5 := .app (.lam (.var 1) (.var 0)) (.var 0)
private abbrev childResult : Tm 5 := familyApp (.var 4) (.var 3) (.var 1) lastIndex
private abbrev childType : Tm 3 := .pi U (.pi (.var 0) childResult)
private abbrev output : Tm 4 := familyApp (.var 3) (.var 2) (.var 2) (.var 1)
private abbrev constructorType : Tm 1 := .pi U (.pi (.var 0) (.pi childType output))
private abbrev row : Row 1 := .param U (.field (.var 0) (.field childType (.result output)))
private abbrev locals : Local 3 := .pi U (.pi (.var 0) (.leaf childResult 0))
private abbrev stored : Stored 5 := ⟨[.var 3],[.var 1,lastIndex],0⟩
private abbrev shared : Shared 1 := .cons U .nil

private def checks : Checks where
  parameter := fun _ a b fuel => match a,b with
    | .univ .relevant (.lit 0),.univ .relevant (.lit 0) => some fuel
    | _,_ => none
  field := fun _ a fuel => match a with
    | .var _ | .pi _ _ => some fuel
    | _ => none

-- These two local domains contain no inductive declaration. The callback
-- recognizes only their concrete forms.
private def positive : Tm n → Bool
  | .univ .relevant (.lit 0) => true
  | .var i => i.val == 0
  | _ => false

private theorem evidence : ParameterEvidence 0 checks := by
  intro n Γ a b fuel left ok
  simp only [checks] at ok
  split at ok
  · exact ⟨⟨_,_,.sort trivial⟩,.refl⟩
  · contradiction

private theorem family_typed (f : HasType 0 Γ fn family) (p : HasType 0 Γ param U)
    (x : HasType 0 Γ ix U) (v : HasType 0 Γ val ix) : HasType 0 Γ (familyApp fn param ix val) U :=
  .app (A := ix) (B := U)
    (.app (A := U) (B := .pi (.var 0) U)
      (.app (A := U) (B := .pi U (.pi (.var 0) U)) f p) x) v

theorem signature_formed : WellFormed 0 signature :=
  .ext .empty (.pi (.sort trivial) (.pi (.sort trivial) (.pi (.var 0) (.sort trivial))))

private theorem sorted : Context.Sorted 0 signature constructorType := by
  have indexOK : HasType 0 insideChild lastIndex (.var 1) :=
    .app (A := .var 1) (B := .var 2) (.lam (.var 1) (.var 2) (.var 0)) (.var 0)
  have childOK := family_typed (Γ := insideChild) (.var 4) (.var 3) (.var 1) indexOK
  have outputOK := family_typed (Γ := .ext beforeChild childType) (.var 3) (.var 2) (.var 2) (.var 1)
  exact ⟨_,_,.pi (.sort trivial) (.pi (.var 0)
    (.pi (.pi (.sort trivial) (.pi (.var 0) childOK)) outputOK))⟩

theorem recursive_second_index :
    HasType 0 insideChild stored.indices[1] (.var 1) ∧ HasType 0 insideChild childResult U := by
  have layers : Declared.Layers (insideChild.get 4) [Tm.var 3,.var 1] (.pi (.var 1) U) :=
    .pi (.pi .nil)
  have atChild : FieldAt row signature 1 beforeChild childType := .param (.later .here)
  exact recursive_index (row := row) (xs := locals) (r := stored) (P := .pi (Tm.var (1 : Fin 5)) U)
    (A := Tm.var (1 : Fin 5)) (B := U)
    sorted evidence (limit := 4) (shared := shared) (fuel := 0) rfl atChild
    (positive := @positive) (observations := 3) (childFuel := 0) rfl (4 : Fin 5)
    (np := 1) (ni := 2) rfl (by decide) 1 (by decide) layers .refl

-- Dropping the prior field or dropping both local binders gives a different
-- expected uniform parameter in the very same parsed child.
theorem missing_prior_field_refused :
    select (4 : Fin 5) 1 2 locals.count locals.remaining locals.endTerm = none := rfl

theorem missing_local_binders_refused :
    select (4 : Fin 5) 1 2 1 locals.remaining locals.endTerm = none := rfl

theorem selecting_previous_field_fails : ¬ FieldAt row signature 0 beforeChild childType := by
  intro h
  cases h with
  | param next => cases next

#print axioms signature_formed
#print axioms recursive_second_index
#print axioms missing_prior_field_refused
#print axioms missing_local_binders_refused
#print axioms selecting_previous_field_fails
end Omega.IndexTyping.ChildExample
