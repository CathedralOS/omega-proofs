import Context

namespace Omega.FormationTyping
open Omega.Dependent
open Omega.IndexTyping.Context (Sorted pi_parts)

private theorem weaken_sorted {Γ : Ctx n} {t : Tm n} (h : Sorted u Γ t) (A : Tm n) :
    Sorted u (.ext Γ A) (wk t) := by
  obtain ⟨k,l,typed⟩ := h
  exact ⟨k,l,rename_typed typed Fin.succ (.ext Γ A) (fun _ => rfl)⟩

theorem lookup_sorted {Γ : Ctx n} (ctx : WellFormed u Γ) (i : Fin n) : Sorted u Γ (Γ.get i) := by
  induction ctx with
  | empty => exact Fin.elim0 i
  | ext earlier domain ih =>
    exact Fin.cases (weaken_sorted ⟨_,_,domain⟩ _) (fun j => weaken_sorted (ih j) _) i

-- A universe term could have acquired a new type by conversion. Removing
-- those conversions still leaves a sort introduction checking its level.
private def levelAtUniverse (u : Nat) : Tm n → Prop
  | .univ _ l => l.Scoped u
  | _ => True

private theorem universe_origin (h : HasType u Γ t T) : levelAtUniverse u t := by
  induction h with
  | sort ok => exact ok
  | convDown _ _ _ _ _ _ _ ih | convUp _ _ _ _ _ _ _ ih => exact ih
  | var | pi | lam | app => trivial

private theorem sorted_universe (h : Sorted u Γ (.univ k l)) : l.Scoped u := by
  obtain ⟨_,_,typed⟩ := h
  exact universe_origin typed

private theorem plug_family (family : HasType u (.ext Γ A) B (.univ kc j)) (arg : HasType u Γ a A) :
    HasType u Γ (plug a B) (.univ kc j) := by
  have env : TypedSub u (.ext Γ A) Γ (one a) := by
    intro i
    refine Fin.cases ?_ (fun x => ?_) i
    · change HasType u Γ a (plug a (wk A))
      rwa [plug_wk]
    · change HasType u Γ (.var x) (plug a (wk (Γ.get x)))
      rw [plug_wk]
      exact .var x
  exact substitution family (one a) Γ env

/-- Every type assigned by the judgment in a well-formed context has a sort.
    This covers dependent applications and both directions of typed beta conversion. -/
theorem regularity (ctx : WellFormed u Γ) (typing : HasType u Γ t T) : Sorted u Γ T := by
  induction typing with
  | var i => exact lookup_sorted ctx i
  | sort ok => exact ⟨_,_,.sort ok⟩
  | pi dom _ ihA ihB =>
    exact ⟨_,_,.sort ⟨sorted_universe (ihA ctx),sorted_universe (ihB (.ext ctx dom))⟩⟩
  | lam dom cod _ _ _ _ => exact ⟨_,_,.pi dom cod⟩
  | app _ arg ihFn _ =>
    obtain ⟨_,⟨kc,j,family⟩⟩ := pi_parts (ihFn ctx)
    exact ⟨kc,j,plug_family family arg⟩
  | convDown _ family arg _ _ _ _ _ => exact ⟨_,_,plug_family family arg⟩
  | convUp dom family arg _ _ ihFamily _ _ =>
    have sc := sorted_universe (ihFamily (.ext ctx dom))
    have fn := HasType.lam dom (HasType.sort sc) family
    exact ⟨_,_,HasType.app fn arg⟩

/-- The lambda scheduler infers the body under the pushed domain, pops the
    binding, and returns the original domain paired with that exact inferred type. -/
theorem inferred_lambda (ctx : WellFormed u Γ) (domain : Sorted u Γ A)
    (body : HasType u (.ext Γ A) b inferredBody) :
    HasType u Γ (.lam A b) (.pi A inferredBody) := by
  obtain ⟨_,_,d⟩ := domain
  obtain ⟨_,_,codomain⟩ := regularity (.ext ctx d) body
  exact .lam d codomain body

namespace Example

private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev typeContext : Ctx 1 := .ext .empty U

-- The inferred codomain of the outer lambda is a Pi depending on its bound
-- type. Beneath the inner binder, de Bruijn index one still denotes that type.
theorem polymorphic_identity :
    HasType 0 .empty (.lam U (.lam (.var 0) (.var 0))) (.pi U (.pi (.var 0) (.var 1))) := by
  have domain : HasType 0 .empty U (.univ .relevant (.next (.lit 0))) := .sort trivial
  have formed : WellFormed 0 typeContext := .ext .empty domain
  have xType : HasType 0 typeContext (.var 0) U := .var 0
  have x : HasType 0 (.ext typeContext (.var 0)) (.var 0) (.var 1) := .var 0
  exact inferred_lambda .empty ⟨_,_,domain⟩ (inferred_lambda formed ⟨_,_,xType⟩ x)

-- Lookup alone accepts any context entry. At universe arity zero the bad
-- parameter in this entry makes the variable's assigned type unformable.
private abbrev badType : Tm n := .univ .relevant (.param 0)
private abbrev badContext : Ctx 1 := .ext .empty badType

theorem malformed_lookup :
    HasType 0 badContext (.var 0) badType ∧ ¬Sorted 0 badContext badType ∧ ¬WellFormed 0 badContext := by
  have impossible : ¬Sorted 0 badContext badType := by
    intro sorted
    exact (Nat.lt_irrefl 0) (sorted_universe sorted)
  have variableOk : HasType 0 badContext (.var 0) badType := .var 0
  exact ⟨variableOk,impossible,fun wf => impossible (regularity wf variableOk)⟩

end Example
#print axioms Example.polymorphic_identity
#print axioms Example.malformed_lookup
#print axioms lookup_sorted
#print axioms regularity
#print axioms inferred_lambda
end Omega.FormationTyping
