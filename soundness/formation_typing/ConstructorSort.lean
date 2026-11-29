import FormationInfer
import Cursor

namespace Omega.FormationTyping
open Omega.Dependent Omega.IndexTyping Omega.FormationLevels

-- Keep the original typing judgment and record the equality between its
-- universe expression and the one returned by the production level operations.
def OriginalSort (u : Nat) (Γ : Ctx n) (t : Tm n) (k : Kind) (level : Level) : Prop :=
  ∃ l, HasType u Γ t (.univ k l) ∧ ∀ ρ, denote ρ l = denote ρ level

def OriginalLeaves (ops : Other) (u : Nat) (Γ : Ctx n) : Tm n → Prop
  | .univ _ _ => True
  | .pi A B => OriginalLeaves ops u Γ A ∧ OriginalLeaves ops u (.ext Γ A) B
  | t => ∀ fuel k l left, asSort (infer ops u Γ t fuel) = some (k,l,left) → OriginalSort u Γ t k l

theorem asSort_literal (k : Kind) (l : Level) (fuel : Nat) :
    asSort (n := n) (some (.univ k l,fuel)) = some (k,l,fuel) := by
  cases fuel <;> rfl

@[simp] theorem asSort_none : asSort (none : Result n) = none := rfl

theorem variable_leaf (i : Fin n) (declared : Γ.get i = .univ k l) :
    OriginalLeaves ops u Γ (.var i) := by
  intro fuel q e left ok
  simp only [infer,declared,asSort_literal,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨rfl,rfl,rfl⟩ := ok
  exact ⟨_,declared ▸ HasType.var i,fun _ => rfl⟩

theorem telescope_sort (t : Tm n) (Γ : Ctx n) (leaves : OriginalLeaves ops u Γ t)
    (ok : asSort (infer ops u Γ t fuel) = some (k,l,left)) : OriginalSort u Γ t k l := by
  induction t generalizing fuel k l left with
  | var | app | lam => exact leaves _ _ _ _ ok
  | univ q e =>
    cases sc : inScope u e with
    | false => simp [infer,sc,asSort] at ok
    | true =>
      cases s : successor e with
      | none => simp [infer,sc,s,asSort] at ok
      | some v =>
        simp [infer,sc,s,asSort_literal] at ok
        obtain ⟨rfl,rfl,rfl⟩ := ok
        exact ⟨_,.sort ((scope_check e).mp sc),fun ρ => (successor_denote ρ s).symm⟩
  | pi A B ia ib =>
    cases dom : asSort (infer ops u Γ A fuel) with
    | none => simp [infer,dom] at ok
    | some a =>
      obtain ⟨kd,d,afterDomain⟩ := a
      cases cod : asSort (infer ops u (.ext Γ A) B afterDomain) with
      | none => simp [infer,dom,cod] at ok
      | some b =>
        obtain ⟨kc,c,rest⟩ := b
        simp [infer,dom,cod,asSort_literal] at ok
        obtain ⟨rfl,rfl,rfl⟩ := ok
        obtain ⟨d',domain,ed⟩ := ia _ leaves.1 dom
        obtain ⟨c',body,ec⟩ := ib _ leaves.2 cod
        refine ⟨_,.pi domain body,fun ρ => ?_⟩
        change max (denote ρ d') (denote ρ c') = denote ρ (maximum d c)
        rw [ed,ec,maximum_denote]

-- The initial sort check and constructor descent use a shared budget. The
-- earlier cursor theorem consumes the judgment recovered from the observed
-- sort; it does not require a caller to assert that the whole telescope typed.
theorem admitted_cursor {t : Tm n} (leaves : OriginalLeaves ops u Γ t)
    (sorted : asSort (infer ops u Γ t initial) = some (k,l,remaining))
    (sound : Cursor.ParameterEvidence u checks)
    (parsed : Cursor.scanBudget checks limit shared Γ t remaining = some (row,last)) :
    row.Valid u Γ ∧ row.paramCount=shared.count ∧ Cursor.Descent checks shared Γ t remaining row last := by
  obtain ⟨_,typed,_⟩ := telescope_sort _ _ leaves sorted
  exact Cursor.cursor_budget_typed _ sound _ _ _ _ ⟨_,_,typed⟩ parsed

#print axioms asSort_literal
#print axioms variable_leaf
#print axioms telescope_sort
#print axioms admitted_cursor
end Omega.FormationTyping
