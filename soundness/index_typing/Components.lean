import Declared
import ChildTyping

namespace Omega.IndexTyping.Components
open Omega.Dependent
open Omega.IotaFormation.Minor
open Omega.IotaFormation.ChildTyping (Spines)
open Omega.IndexTyping.Declared (Layers declared_split)

/-- A family and its motive (or recursor) consume the same ordered indices.
    Their return types can differ. Under every supplied index, compare the
    next domains in the same context after substituting that actual index
    into both codomains. The relation carries no typing of those indices. -/
inductive Domains (u : Nat) (Γ : Ctx n) : Tm n → Tm n → List (Tm n) → Tm n → Tm n → Prop where
  | nil : Domains u Γ S T [] S T
  | pi : Cast u Γ A D → Domains u Γ (plug a B) (plug a E) xs S T →
      Domains u Γ (.pi A B) (.pi D E) (a :: xs) S T

theorem Domains.family_layers (ds : Domains u Γ F M ix S T) : Layers F ix S := by
  induction ds with
  | nil => exact .nil
  | pi _ _ ih => exact .pi ih

theorem Domains.transport (ds : Domains u Γ F M ix S T) (args : Arguments u Γ F ix S) :
    Arguments u Γ M ix T := by
  induction ds with
  | nil => exact .nil
  | pi dom _ ih =>
    cases args with
    | cons typed tail => exact .cons (dom.apply typed) (ih tail)

abbrev familyApp (i : Fin n) (params ix : List (Tm n)) : Tm n :=
  (params ++ ix).foldl Tm.app (.var i)

/-- The contextual declaration at i is the selected family. Its application
    is known to be a type. The major's result must be that same application
    at exactly the indices decoded from the goal. -/
theorem minor_components (x : Goal) {Γ : Ctx n} {g : Globals n}
    (i : Fin n) (params ix : List (Tm n))
    (family : HasType u Γ (familyApp i params ix) (.univ fk fl))
    (parameters : Layers (Γ.get i) params P) (expose : Cast u Γ P F)
    (domains : Domains u Γ F motTy ix S (.pi (familyApp i params ix) Z))
    (motive : decode g x.motive = some mot) (indices : x.indices.mapM (decode g) = some ix)
    (head : decode g x.majorHead = some f) (operands : x.majorArgs.mapM (decode g) = some xs)
    (typedMotive : HasType u Γ mot motTy) (typedHead : HasType u Γ f fTy)
    (constructorArgs : Arguments u Γ fTy xs (familyApp i params ix))
    (resultSort : plug (xs.foldl Tm.app f) Z = .univ k l) : x.Components u g Γ := by
  obtain ⟨_,checked,_,_,_⟩ := declared_split i family parameters expose domains.family_layers
  exact ⟨_,_,_,_,_,_,_,_,_,_,motive,indices,head,operands,typedMotive,
    domains.transport checked,typedHead,constructorArgs,resultSort⟩

/-- The recursive field must return the selected family application. The
    family application supplies the operand typings for both the recursive
    call and its target motive in the field's binder context. -/
theorem child_components (x : Spines) {Γ : Ctx n} {g : Globals n}
    (i : Fin n) (params ix : List (Tm n))
    (family : HasType u Γ (familyApp i params ix) (.univ fk fl))
    (parameters : Layers (Γ.get i) params P) (expose : Cast u Γ P F)
    (recDomains : Domains u Γ F recTy ix S (.pi (familyApp i params ix) B))
    (motDomains : Domains u Γ F motTy ix S (.pi (familyApp i params ix) Z))
    (recursor : decode g x.recursor = some recFn) (motive : decode g x.motive = some mot)
    (field : decode g x.field = some fld) (indices : x.indices.mapM (decode g) = some ix)
    (variables : x.variables.mapM (decode g) = some vs)
    (typedRec : HasType u Γ recFn recTy) (typedMotive : HasType u Γ mot motTy)
    (typedField : HasType u Γ fld fldTy) (fieldArgs : Arguments u Γ fldTy vs (familyApp i params ix))
    (result : plug (vs.foldl Tm.app fld) B = .app (ix.foldl Tm.app mot) (vs.foldl Tm.app fld))
    (resultSort : plug (vs.foldl Tm.app fld) Z = .univ k l) : x.Components u g Γ := by
  obtain ⟨_,checked,_,_,_⟩ := declared_split i family parameters expose recDomains.family_layers
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,recursor,motive,field,indices,variables,typedRec,
    recDomains.transport checked,typedMotive,motDomains.transport checked,typedField,fieldArgs,
    result,resultSort⟩

namespace Example
private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev Γ : Ctx 4 :=
  .ext (.ext (.ext (.ext .empty U) (.pi (.var 0) U)) (.var 1)) (.app (.var 1) (.var 0))
-- The second index domain is P applied to the first index. The target uses
-- an explicit type-level beta expansion of that domain and a different tail.
private abbrev expanded (A : Tm n) := Tm.app (.lam U (.var 0)) A
private abbrev familyType : Tm 4 := .pi (.var 3) (.pi (.app (.var 3) (.var 0)) U)
private abbrev motiveType : Tm 4 :=
  .pi (.var 3) (.pi (expanded (.app (.var 3) (.var 0))) (.pi U U))

theorem matching_dependent_domains (a y : Tm 4) (aTyped : HasType 0 Γ a (.var 3)) :
    Domains 0 Γ familyType motiveType [a,y] U (.pi U U) := by
  refine .pi .refl (.pi ?_ .nil)
  exact Cast.up (A := U) (B := .var 0) (a := .app (.var 2) a)
    (.sort trivial) (.var 0) (.app (B := U) (.var 2) aTyped)

end Example

#print axioms Domains.family_layers
#print axioms Domains.transport
#print axioms minor_components
#print axioms child_components
#print axioms Example.matching_dependent_domains
end Omega.IndexTyping.Components
