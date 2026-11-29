import ConstructorSort
import SpineInference
import FamilyExposure

namespace Omega.FormationTyping.Example
open Omega.Dependent Omega.IndexTyping Omega.FormationLevels
open Omega.FormationTyping.SpineInference

theorem application_leaf {Γ : Ctx n} {f a : Tm n} (valid : ContextScoped u Γ)
    (found : spine Γ (.app f a) = some (.univ k l)) : OriginalLeaves other u Γ (.app f a) := by
  intro fuel q v left ok
  simp [infer,other,found,asSort_literal] at ok
  obtain ⟨rfl,rfl,rfl⟩ := ok
  exact ⟨_,(spine_sound valid found).1,fun _ => rfl⟩

private abbrev U : Tm n := .univ .relevant (.lit 0)
-- F takes its shared parameter, an index X and a witness of type X.
private abbrev signature : Ctx 1 := .ext .empty (.pi U (.pi U (.pi (.var 0) U)))
private abbrev localCtx : Ctx 4 := .ext (.ext (.ext signature U) U) (.var 0)
private abbrev result (w : Tm 4) : Tm 4 := .app (.app (.app (.var 3) (.var 2)) (.var 1)) w
private abbrev constructorType (w : Tm 4) : Tm 1 := .pi U (.pi U (.pi (.var 0) (result w)))

theorem signature_formed : WellFormed 0 signature :=
  .ext .empty (.pi (.sort trivial) (.pi (.sort trivial) (.pi (.var 0) (.sort trivial))))

private theorem local_scoped : ContextScoped 0 localCtx :=
  scope_of_formed_context (.ext (.ext (.ext signature_formed (.sort trivial)) (.sort trivial)) (.var 0))

private def checks : Cursor.Checks where
  parameter := fun _ a b left => match a,b with
    | .univ .relevant (.lit 0),.univ .relevant (.lit 0) => some left
    | _,_ => none
  field := fun _ _ left => some left

private theorem evidence : Cursor.ParameterEvidence 0 checks := by
  intro n Γ a b fuel left ok
  simp only [checks] at ok
  split at ok
  · exact ⟨⟨_,_,.sort trivial⟩,.refl⟩
  · contradiction

private abbrev row : Cursor.Row 1 := .param U (.field U (.field (.var 0) (.result (result (.var 0)))))
private abbrev stored : Selection.Stored 4 := ⟨[.var 2],[.var 1,.var 0],0⟩

theorem constructor_selected :
    OriginalSort 0 signature (constructorType (.var 0)) .relevant (.lit 1) ∧
    HasType 0 localCtx stored.indices[1] (.var 1) := by
  have leaves : OriginalLeaves other 0 signature (constructorType (.var 0)) :=
    ⟨trivial,trivial,variable_leaf 0 (k := .relevant) (l := .lit 0) rfl,
      application_leaf local_scoped (k := .relevant) (l := .lit 0) rfl⟩
  have checked : asSort (infer other 0 signature (constructorType (.var 0)) 0) =
      some (.relevant,.lit 1,0) := rfl
  have descended := admitted_cursor leaves checked evidence (limit := 4)
    (shared := .cons U .nil) (row := row) (last := 0) rfl
  obtain ⟨_,_,sortedHead⟩ := row.end_sorted descended.1
  have picked := Selection.selection_exact (3 : Fin 4) 1 2 2 0 row.head (r := stored) (by decide) rfl
  rw [←picked.term] at sortedHead
  have typed := FamilyExposure.observed_index (params := stored.parameters) (indices := stored.indices)
    (3 : Fin 4) sortedHead 1 (by decide) (.pi (fuel := 0) rfl (.pi (fuel := 0) rfl .nil))
    (P := .pi (Tm.var (1 : Fin 4)) U) (A := .var 1) (B := U) (fuel := 0) rfl
  exact ⟨telescope_sort _ _ leaves checked,typed.1⟩

-- The substituted first index is X. Supplying X itself for y gives it type U.
theorem wrong_witness_refused : infer other 0 signature (constructorType (.var 1)) 0 = none := rfl

private abbrev hiddenSort : Tm n := .app (.lam (.univ .relevant (.next (.lit 0))) (.var 0)) U
private abbrev hiddenCtx : Ctx 1 := .ext .empty hiddenSort
private abbrev twoReads : Tm 1 := .pi (.var 0) (.var 1)

theorem hidden_context_formed : WellFormed 0 hiddenCtx := by
  exact .ext .empty (.app (A := .univ .relevant (.next (.lit 0))) (B := .univ .relevant (.next (.lit 0)))
    (.lam (.sort trivial) (.sort trivial) (.var 0)) (.sort trivial))

theorem shared_sort_budget :
    asSort (infer other 0 hiddenCtx twoReads 2) = some (.relevant,.lit 0,0) ∧
    infer other 0 hiddenCtx twoReads 1 = none ∧
    Judgment 0 hiddenCtx twoReads U :=
  ⟨rfl,rfl,infer_sort_correct other_sound hiddenCtx
    (Declarative.of_original hidden_context_formed)
    (fuel := 2) (left := 0) rfl⟩

-- The annotation's inferred type reduces first in function position. This
-- computation cannot start with a root contraction of the entire type.
private abbrev V : Tm n := .univ .relevant (.next (.lit 0))
private abbrev twoStep : Tm n := .app (.app (.lam V (.lam V (.var 1))) U) U
private abbrev annotationCtx : Ctx 1 := .ext .empty twoStep
private abbrev identityOnAnnotation : Tm 1 := .lam (.var 0) (.var 0)

theorem typed_hidden_annotation :
    WellFormed 0 annotationCtx ∧
    infer other 0 annotationCtx identityOnAnnotation 1 = none ∧
    infer other 0 annotationCtx identityOnAnnotation 2 = some (.pi (.var 0) (.var 1),0) ∧
    Declarative.Derives 0 annotationCtx identityOnAnnotation (.pi (.var 0) (.var 1)) := by
  have fn : HasType 0 .empty (.lam V (.lam V (.var 1))) (.pi V (.pi V V)) :=
    .lam (.sort trivial) (.pi (.sort trivial) (.sort trivial)) (.lam (.sort trivial) (.sort trivial) (.var 1))
  have once := HasType.app (B := .pi V V) fn (HasType.sort (k := .relevant) (l := .lit 0) trivial)
  have valid : WellFormed 0 annotationCtx := .ext .empty (.app (A := V) (B := V) once (.sort trivial))
  exact ⟨valid,rfl,rfl,(infer_correct other other_sound _ _ (Declarative.of_original valid) 2
    (T := .pi (.var 0) (.var 1)) (left := 0) rfl).1⟩

#print axioms typed_hidden_annotation
#print axioms application_leaf
#print axioms signature_formed
#print axioms constructor_selected
#print axioms wrong_witness_refused
#print axioms hidden_context_formed
#print axioms shared_sort_budget
end Omega.FormationTyping.Example
