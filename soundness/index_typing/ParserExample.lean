import Selection

namespace Omega.IndexTyping.ParserExample
open Omega.Dependent Omega.IndexTyping.Cursor Omega.IndexTyping.Selection

private abbrev U : Tm n := .univ .relevant (.lit 0)
private def identityApp (x : Tm n) := Tm.app (.lam U (.var 0)) x
private def hidden (x : Tm n) := Tm.app (.lam U (.pi (.var 0) U)) x

-- F takes a uniform type P followed by two indices X : Type and y : X.
-- Its last binder appears only after contracting the type-level redex.
private def signature : Ctx 1 :=
  .ext .empty (.pi U (.pi U (hidden (.var 0))))
private abbrev localCtx : Ctx 4 := .ext (.ext (.ext signature U) U) (.var 0)
private abbrev betaParam : Tm 4 := identityApp (.var 2)
private def result (p : Tm 4) : Tm 4 := .app (.app (.app (.var 3) p) (.var 1)) (.var 0)
private def constructorType : Tm 1 := .pi U (.pi U (.pi (.var 0) (result betaParam)))
private abbrev constructorSort : Tm n :=
  .univ .relevant (.join (.next (.lit 0)) (.join (.next (.lit 0)) (.join (.lit 0) (.lit 0))))
private def hiddenConstructor : Tm 1 := .app (.lam constructorSort (.var 0)) constructorType
private def shared : Shared 1 := .cons U .nil
private def row : Row 1 := .param U (.field U (.field (.var 0) (.result (result betaParam))))
private def stored : Stored 4 := ⟨[betaParam],[.var 1,.var 0],0⟩

theorem signature_formed : WellFormed 0 signature := by
  let level := Level.join (.lit 0) (.next (.lit 0))
  have last : HasType 0 (.ext (.ext .empty U) U) (hidden (.var 0)) (.univ .relevant level) :=
    .app (A := U) (B := .univ .relevant level)
      (.lam (.sort trivial) (.sort ⟨trivial,trivial⟩) (.pi (.var 0) (.sort trivial))) (.var 0)
  exact .ext .empty (.pi (.sort trivial) (.pi (.sort trivial) last))

-- This callback admits just the concrete uniform parameter declaration.
-- Its dependent type and the comparison evidence follow from the patterns.
private def checks : Checks where
  parameter := fun _ a b left => match a,b with
    | .univ .relevant (.lit 0), .univ .relevant (.lit 0) => some left
    | _,_ => none
  field := fun _ a left => match a with
    | .univ .relevant (.lit 0) | .var _ => some left
    | _ => none

private theorem evidence : ParameterEvidence 0 checks := by
  intro n Γ a b fuel left ok
  simp only [checks] at ok
  split at ok
  · exact ⟨⟨_,_,.sort trivial⟩,.refl⟩
  · contradiction

private theorem expose : Cast 0 localCtx (hidden (.var 1)) (.pi (.var 1) U) :=
  Cast.down (A := U) (B := .pi (.var 0) U) (a := .var 1)
    (.sort trivial) (.pi (.var 0) (.sort trivial)) (.var 1)

private theorem param_typed : HasType 0 localCtx betaParam U :=
  .app (A := U) (B := U) (.lam (.sort trivial) (.sort trivial) (.var 0)) (.var 2)

private theorem sorted : Context.Sorted 0 signature hiddenConstructor := by
  have paramApp : HasType 0 localCtx (.app (.var 3) betaParam) (.pi U (hidden (.var 0))) :=
    .app (A := U) (B := .pi U (hidden (.var 0))) (.var 3) param_typed
  have indexApp : HasType 0 localCtx (.app (.app (.var 3) betaParam) (.var 1)) (hidden (.var 1)) :=
    .app (A := U) (B := hidden (.var 0)) paramApp (.var 1)
  have last : HasType 0 localCtx (result betaParam) U :=
    .app (A := .var 1) (B := U) (expose.apply indexApp) (.var 0)
  have constructorOK : HasType 0 signature constructorType constructorSort :=
    .pi (.sort trivial) (.pi (.sort trivial) (.pi (.var 0) last))
  have levelOK : Level.Scoped 0 (.join (.next (.lit 0)) (.join (.next (.lit 0)) (.join (.lit 0) (.lit 0)))) :=
    ⟨trivial,trivial,trivial,trivial⟩
  exact ⟨_,_,HasType.app (A := constructorSort) (B := constructorSort)
    (.lam (.sort levelOK) (.sort levelOK) (.var 0)) constructorOK⟩

-- The cursor spends one step exposing the constructor, then crosses its
-- shared parameter and two fields. Selection spends the last step recognizing
-- the uniform parameter and retains both indices.
private theorem layers : Declared.Layers (localCtx.get 3) [betaParam,.var 1] (hidden (.var 1)) := by
  apply Declared.Layers.pi
  apply Declared.Layers.pi
  exact .nil

theorem recovered_second_index :
    HasType 0 localCtx stored.indices[1] (.var 1) ∧
    HasType 0 localCtx (result betaParam) U := by
  exact parsed_index (row := row) (r := stored) (P := hidden (Tm.var (1 : Fin 4)))
    (A := Tm.var (1 : Fin 4)) (B := U)
    sorted evidence (limit := 4) (shared := shared) (fuel := 2) rfl (3 : Fin 4)
    (np := 1) (ni := 2) (depth := 2) (remaining := 1) rfl (by decide)
    1 (by decide) layers expose

theorem shared_budget_trace :
    Descent checks shared signature hiddenConstructor 2 row 1 ∧
    UniformSteps 1 2 0 1 stored.parameters 0 := by
  obtain ⟨_,steps,_,uniforms⟩ := parsed_selection (row := row) (r := stored) sorted evidence
    (shared := shared) (limit := 4) (fuel := 2) (left := 1) rfl (3 : Fin 4)
    (ni := 2) rfl (by decide)
  exact ⟨steps,uniforms⟩

-- The template for the second index is variable zero in the telescope [P,X].
-- Canonical selection substitutes the first stored index X into that slot.
theorem canonical_second_index : ParamAgreement.TypedModulo 0 localCtx stored.indices[1] (.var 1) := by
  obtain ⟨_,checked⟩ := parsed_canonical_index (row := row) (r := stored) (P := hidden (Tm.var (1 : Fin 4)))
    (B := U) sorted evidence (shared := shared) (limit := 4) (fuel := 2) (left := 1)
    rfl (3 : Fin 4) (ni := 2) rfl (by decide) 1 (by decide)
    (Fin.elim0 : Sub 0 4) (Tm.var (0 : Fin 2)) layers expose
  exact checked

-- Replacing the uniform P with the first index X is well scoped and preserves
-- arity, but selection rejects it. Zero fuel also refuses the original P.
theorem wrong_uniform_refused :
    select 3 1 2 2 1 (result (identityApp (.var 1))) = none := rfl

theorem exhausted_uniform_refused : select 3 1 2 2 0 (result betaParam) = none := rfl

theorem wrong_index_domain_refused :
    ¬ Cast 0 localCtx (hidden (.var 1)) (.pi (.var 2) U) := by
  intro wrong
  have clash := (cast_pi_injective (expose.symm.trans wrong)).1
  exact (by decide : (1 : Fin 4) ≠ 2) (Tm.var.inj clash)

private theorem reaches_variable {S T : Tm n} (eq : Preservation.RootEq S T) (i : Fin n) :
    Preservation.Steps Preservation.Root S (Tm.var i) ↔
    Preservation.Steps Preservation.Root T (Tm.var i) := by
  induction eq with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second
  | beta =>
    constructor
    · intro steps
      cases steps with
      | next first tail => exact Preservation.root_deterministic first .beta ▸ tail
    · exact fun tail => .next .beta tail

-- Even if a consumer disregards the parser's selected type, the typing rules
-- cannot give y the unrelated type P through a different conversion path.
theorem selected_index_has_no_wrong_type : ¬ HasType 0 localCtx stored.indices[1] (.var 2) := by
  intro wrong
  have cast : Cast 0 localCtx (.var 1) (.var 2) := Declared.invert_variable (i := 0) wrong
  have path := (reaches_variable cast.root_eq 1).mp (.refl _)
  generalize eq : (Tm.var (1 : Fin 4)) = t at path
  cases path with
  | refl => exact (by decide : (1 : Fin 4) ≠ 2) (Tm.var.inj eq)
  | next first _ => cases first

#print axioms recovered_second_index
#print axioms shared_budget_trace
#print axioms canonical_second_index
#print axioms signature_formed
#print axioms wrong_uniform_refused
#print axioms exhausted_uniform_refused
#print axioms wrong_index_domain_refused
#print axioms selected_index_has_no_wrong_type
end Omega.IndexTyping.ParserExample
