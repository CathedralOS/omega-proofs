import Child
import FamilyExposure

namespace Omega.IndexTyping.FieldCall
open Omega.Dependent Omega.IndexTyping.Cursor Omega.IndexTyping.Child Omega.IndexTyping.Selection

structure Target (n : Nat) where
  family : Fin n
  member : Nat
  indexCount : Nat

-- Resolution identifies a member of the mutual family, its ambient
-- declaration and its declared index count. Its checks on the constant and
-- ordered universe instance are primitive here, as are occurrence and levels.
structure Primitives where
  inferSort : {n : Nat} → Ctx n → Tm n → Nat → Option (Level × Nat)
  sortAllowed : Level → Bool
  occurs : {n : Nat} → Tm n → Bool
  resolve : {n : Nat} → Ctx n → Tm n → Option (Target n)
  memberAllowed : Nat → Bool

structure ChildResult (m : Nat) where
  locals : Local m
  target : Target locals.scope
  stored : Stored locals.scope

def runChild (p : Primitives) (np ordinal observations : Nat) (Δ : Ctx m) (d : Tm m)
    (childFuel : Nat) : Option (ChildResult m) := do
  let xs ← peel (fun a => !(p.occurs a)) observations Δ d childFuel
  let target ← p.resolve (xs.context Δ) xs.endTerm
  let stored ← selectChild xs target.family np target.indexCount ordinal
  if stored.indices.any p.occurs then none
  else if p.memberAllowed target.member then return ⟨xs,target,stored⟩ else none

-- After the shared parameters, the context contains exactly one additional
-- binding per preceding field. Only the infer-sort and normalization calls
-- consume budget. Ordinary fields return the budget left by infer-sort.
def fieldCheck (p : Primitives) (base np observations : Nat) (Δ : Ctx m) (d : Tm m)
    (fuel : Nat) : Option Nat := do
  let (level,afterSort) ← p.inferSort Δ d fuel
  if !p.sortAllowed level then none
  else if p.occurs d then
    let child ← runChild p np (m-(base+np)) observations Δ d afterSort
    return child.stored.left
  else return afterSort

abbrev Parameter := {n : Nat} → Ctx n → Tm n → Tm n → Nat → Option Nat

def checks (p : Primitives) (param : Parameter) (base np observations : Nat) : Checks :=
  ⟨@param,fieldCheck p base np observations⟩

structure ChildStages (p : Primitives) (np ordinal observations : Nat) (Δ : Ctx m)
    (d : Tm m) (fuel : Nat) (r : ChildResult m) : Prop where
  peeled : peel (fun a => !(p.occurs a)) observations Δ d fuel = some r.locals
  resolved : p.resolve (r.locals.context Δ) r.locals.endTerm = some r.target
  selected : selectChild r.locals r.target.family np r.target.indexCount ordinal = some r.stored
  indicesFree : r.stored.indices.any p.occurs = false
  levelOK : p.memberAllowed r.target.member = true

theorem child_stages (ok : runChild p np ordinal observations Δ d fuel = some r) :
    ChildStages p np ordinal observations Δ d fuel r := by
  cases h : peel (fun a => !(p.occurs a)) observations Δ d fuel with
  | none => simp [runChild,h] at ok
  | some xs =>
    cases t : p.resolve (xs.context Δ) xs.endTerm with
    | none => simp [runChild,h,t] at ok
    | some target =>
      cases s : selectChild xs target.family np target.indexCount ordinal with
      | none => simp [runChild,h,t,s] at ok
      | some stored =>
        simp [runChild,h,t,s] at ok
        obtain ⟨free,allowed,rfl⟩ := ok
        exact ⟨h,t,s,by simpa using free,allowed⟩

theorem field_stages {p : Primitives} {d : Tm m} (hit : p.occurs d = true)
    (ok : fieldCheck p base np observations Δ d fuel = some afterField) :
    ∃ (level : Level) (afterSort : Nat) (r : ChildResult m), p.inferSort Δ d fuel = some (level,afterSort) ∧
      p.sortAllowed level = true ∧ ChildStages p np (m-(base+np)) observations Δ d afterSort r ∧
      afterField = r.stored.left := by
  cases h : p.inferSort Δ d fuel with
  | none => simp [fieldCheck,h] at ok
  | some pair =>
    obtain ⟨level,afterSort⟩ := pair
    cases a : p.sortAllowed level with
    | false => simp [fieldCheck,h,a] at ok
    | true =>
      cases c : runChild p np (m-(base+np)) observations Δ d afterSort with
      | none => simp [fieldCheck,h,a,hit,c] at ok
      | some r =>
        refine ⟨level,afterSort,r,rfl,a,child_stages c,?_⟩
        simpa [fieldCheck,h,a,hit,c] using ok.symm

-- Retain the actual suffix of the outer scan so the budget returned by the
-- selected child is the budget supplied to the next constructor observation.
theorem field_continuation {row : Row n} {d : Tm m} (field : FieldAt row Γ ordinal Δ d)
    (trace : Descent ops shared Γ t fuel row last) :
    ∃ (left more : Nat) (B : Tm (m+1)) (tail : Row (m+1)), ops.field Δ d left = some more ∧
      Descent ops .nil (.ext Δ d) B more tail last := by
  induction field generalizing fuel with
  | here => cases trace with | field _ checked next => exact ⟨_,_,_,_,checked,next⟩
  | param _ ih => cases trace with | param _ _ next => exact ih next
  | later _ ih => cases trace with | field _ _ next => exact ih next

def TypedIndices (u : Nat) (Δ : Ctx m) (r : ChildResult m) : Prop :=
  ∀ (j : Nat) (ok : j < r.stored.indices.length) (P A : Tm r.locals.scope) (B : Tm (r.locals.scope+1)),
    Declared.Layers ((r.locals.context Δ).get r.target.family)
      (r.stored.parameters ++ r.stored.indices.take j) P →
    Cast u (r.locals.context Δ) P (.pi A B) →
    HasType u (r.locals.context Δ) r.stored.indices[j] A ∧
      HasType u (r.locals.context Δ)
        (.app ((r.stored.parameters ++ r.stored.indices.take j).foldl Tm.app (.var r.target.family))
          r.stored.indices[j]) (plug r.stored.indices[j] B)

-- These two runs inspect the separate declared family telescope. The budget
-- used to expose its Pi layers is independent of the constructor scan.
def ObservedIndices (u : Nat) (Δ : Ctx m) (r : ChildResult m) : Prop :=
  ∀ (j : Nat) (ok : j < r.stored.indices.length) (prefixFuel layerFuel remaining : Nat)
    (P A : Tm r.locals.scope) (B : Tm (r.locals.scope+1)),
    FamilyExposure.expose prefixFuel ((r.locals.context Δ).get r.target.family)
      (r.stored.parameters ++ r.stored.indices.take j) = some (P,layerFuel) →
    Head.run layerFuel P [] = some (.pi A B,remaining) →
    HasType u (r.locals.context Δ) r.stored.indices[j] A ∧
      HasType u (r.locals.context Δ)
        (.app ((r.stored.parameters ++ r.stored.indices.take j).foldl Tm.app (.var r.target.family))
          r.stored.indices[j]) (plug r.stored.indices[j] B)

theorem recursive_field {row : Row n} {d : Tm m} (p : Primitives) (param : Parameter)
    (observations : Nat) (shared : Shared n) (typed : Context.Sorted u Γ t)
    (sound : ParameterEvidence u (checks p @param n shared.count observations))
    (parsed : scanBudget (checks p @param n shared.count observations) limit shared Γ t fuel = some (row,last))
    (field : FieldAt row Γ ordinal Δ d) (hit : p.occurs d = true) :
    ∃ (left : Nat) (level : Level) (afterSort : Nat) (r : ChildResult m) (B : Tm (m+1)) (tail : Row (m+1)),
      p.inferSort Δ d left = some (level,afterSort) ∧ p.sortAllowed level = true ∧
      ChildStages p shared.count ordinal observations Δ d afterSort r ∧
      Descent (checks p @param n shared.count observations) .nil (.ext Δ d) B r.stored.left tail last ∧
      (ordinal+r.locals.count+shared.count ≤ 2^32 →
        TypedIndices u Δ r ∧ ObservedIndices u Δ r) := by
  obtain ⟨valid,_,trace⟩ := cursor_budget_typed _ sound _ _ _ _ typed parsed
  have pos := field_position field trace
  have ordinalEq : m-(n+shared.count) = ordinal := by omega
  obtain ⟨left,more,B,tail,checked,cont⟩ := field_continuation field trace
  obtain ⟨level,afterSort,r,inf,allowed,stages,endEq⟩ := field_stages hit checked
  rw [ordinalEq] at stages
  refine ⟨left,level,afterSort,r,B,tail,inf,allowed,stages,endEq ▸ cont,?_⟩
  intro fits
  constructor
  · intro j ok P A C layers next
    have scanned : scan (checks p @param n shared.count observations) limit shared Γ t fuel = some row := by
      simp [scan,parsed]
    exact recursive_index typed sound scanned field stages.peeled r.target.family stages.selected fits j ok layers next
  · intro j ok prefixFuel layerFuel remaining P A C earlier next
    obtain ⟨_,_,judgment⟩ := peel_sorted _ _ _ (field_sorted field valid) stages.peeled
    have facts := selection_exact r.target.family shared.count r.target.indexCount
      (ordinal+r.locals.count) r.locals.remaining r.locals.endTerm fits stages.selected
    rw [←facts.term] at judgment
    obtain ⟨path⟩ := FamilyExposure.exposed_prefix _ earlier
    exact FamilyExposure.observed_index r.target.family judgment j ok path next

namespace Example
private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev identityApp (a : Tm n) := Tm.app (.lam U (.var 0)) a
private abbrev sig : Ctx 1 := .ext .empty (.pi U (.pi U U))
private abbrev shared : Shared 1 := .cons U .nil
private abbrev domain : Tm 2 := .app (.app (.var 1) (identityApp (.var 0))) (.var 0)
private abbrev result : Tm 3 := .app (.app (.var 2) (.var 1)) (.var 1)
private abbrev constructorType : Tm 1 := .pi U (.pi domain (identityApp result))
private abbrev row : Row 1 := .param U (.field domain (.result result))

-- The sort callback charges one unit. The recursive child then spends a unit
-- normalizing its uniform parameter. The outer result spends the third unit
-- exposing its family. The two checks therefore cannot reuse the same unit.
private def prim (allowMember : Bool) : Primitives where
  inferSort := fun _ _ fuel => match fuel with
    | 0 => none
    | k+1 => some (.lit 0,k)
  sortAllowed := fun l => match l with
    | .lit 0 => true
    | _ => false
  occurs := fun t => match t with
    | .app _ _ => true
    | _ => false
  resolve := fun _ t => match t with
    | .app (.app (.var i) _) _ => some ⟨i,0,1⟩
    | _ => none
  memberAllowed := fun _ => allowMember

private def param : Parameter := fun _ a b fuel => match a,b with
  | .univ .relevant (.lit 0),.univ .relevant (.lit 0) => some fuel
  | _,_ => none

theorem three_units_suffice :
    scanBudget (checks (prim true) @param 1 1 1) 3 shared sig constructorType 3 = some (row,0) := rfl
theorem two_units_exhausted :
    scanBudget (checks (prim true) @param 1 1 1) 3 shared sig constructorType 2 = none := rfl
theorem disallowed_member_refused :
    scanBudget (checks (prim false) @param 1 1 1) 3 shared sig constructorType 3 = none := rfl
-- This primitive also marks the variable used in the index as an occurrence.
theorem prohibited_index_refused :
    scanBudget (checks {prim true with occurs := fun _ => true} @param 1 1 1)
      3 shared sig constructorType 3 = none := rfl
end Example

#print axioms child_stages
#print axioms field_stages
#print axioms field_continuation
#print axioms recursive_field
#print axioms Example.three_units_suffice
#print axioms Example.two_units_exhausted
#print axioms Example.disallowed_member_refused
#print axioms Example.prohibited_index_refused
end Omega.IndexTyping.FieldCall
