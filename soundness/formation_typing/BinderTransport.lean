import ContextSubstitution

namespace Omega.FormationTyping.BinderTransport
open Omega.Dependent Declarative Contextual

theorem unweaken_equal {L R : Tm n} (eq : Equal (wk L) (wk R)) : Equal L R := by
  let dummy : Tm n := .univ .relevant (.lit 0)
  have e : Equal (plug dummy (wk L)) (plug dummy (wk R)) := eq.subst (one dummy)
  simpa only [plug_wk] using e

-- An identity substitution between two extended contexts assigns the
-- newest variable its old domain in the context with the new domain.
theorem native_identity_domain {Γ : Ctx n} (env : TypedEnvironment u (.ext Γ R) (.ext Γ L) Tm.var) :
    Equal L R := by
  have use := env 0
  rw [sub_vars] at use
  change Derives u (.ext Γ L) (.var 0) (wk R) at use
  have left : Derives u (.ext Γ L) (.var 0) (wk L) := .var 0
  exact unweaken_equal (type_unique left use)

theorem contextual_identity {Γ : Ctx n} (eq : Same u Γ L R (.univ k l)) (target : Derives u Γ R (.univ k l)) :
    ∀ i, Has u (.ext Γ L) (.var i) ((Ctx.ext Γ R).get i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have v : Has u (.ext Γ L) (.var 0) (wk L) := .base (.var 0)
    exact .convert v (eq.weakenConversion L) (rename target Fin.succ _ (fun _ => rfl))
  · exact .base (.var j.succ)

private abbrev U (k : Kind) : Tm n := .univ k (.lit 0)
private abbrev context : Ctx 4 :=
  .ext (.ext (.ext (.ext .empty (U .strict)) (.pi (.var 0) (U .relevant))) (.var 1)) (.var 2)
private abbrev L : Tm 4 := .app (.var 2) (.var 1)
private abbrev R : Tm 4 := .app (.var 2) (.var 0)

private theorem rigid {v : Tm n} (steps : PiEquality.Steps t v) :
    ∀ (f i : Fin n), t = .app (.var f) (.var i) → v = .app (.var f) (.var i) := by
  induction steps with
  | refl => exact fun _ _ e => e
  | cons h _ ih =>
    rintro f i rfl
    cases h with
    | app a b => cases a; cases b; exact ih _ _ rfl

-- Distinct variables p and q inhabit a strict P. A family F can have the
-- same meaning at p and q even though the two neutral types have distinct
-- beta-normal forms. The substitution needed under the binder is contextual.
private theorem strict_fibers : Formed 0 context ∧ Derives 0 context L (U .relevant) ∧
    Derives 0 context R (U .relevant) ∧ Same 0 context L R (U .relevant) ∧ ¬ Equal L R := by
  have formed : Formed 0 context := .ext (.ext (.ext (.ext .empty (.sort trivial))
    (.pi (.var 0) (.sort trivial))) (.var 1)) (.var 2)
  have dom : Derives 0 context (.var 3) (U .strict) := .var 3
  have fn : Derives 0 context (.var 2) (.pi (.var 3) (U .relevant)) := .var 2
  have p : Derives 0 context (.var 1) (.var 3) := .var 1
  have q : Derives 0 context (.var 0) (.var 3) := .var 0
  have x : Derives 0 context L (U .relevant) := .app fn p
  have y : Derives 0 context R (U .relevant) := .app fn q
  have eq : Same 0 context L R (U .relevant) :=
    .app (.known (.core fn fn (.beta .refl))) (.strict dom (.base p) (.base q)) (.base x) (.base y)
  refine ⟨formed,x,y,eq,fun h => ?_⟩
  obtain ⟨v,left,right⟩ := PiEquality.equal_join h
  have different : L ≠ R := by
    intro e
    have bad : (1 : Fin 4) = 0 := Tm.var.inj (Tm.app.inj e).2
    exact (by decide : (1 : Fin 4) ≠ 0) bad
  exact different ((rigid left _ _ rfl).symm.trans (rigid right _ _ rfl))

theorem strict_fiber_binder :
    Formed 0 context ∧ Has 0 (.ext context L) (.var 0) (wk R) ∧
    ¬ TypedEnvironment 0 (.ext context R) (.ext context L) Tm.var := by
  obtain ⟨formed,_,y,eq,apart⟩ := strict_fibers
  exact ⟨formed,contextual_identity eq y 0,fun h => apart (native_identity_domain h)⟩

theorem distinct_domains : ∃ (Γ : Ctx 4) (L R : Tm 4),
    Formed 0 Γ ∧ Derives 0 Γ L (U .relevant) ∧ Derives 0 Γ R (U .relevant) ∧ Same 0 Γ L R (U .relevant) ∧ ¬ Equal L R :=
  ⟨context,L,R,strict_fibers⟩

#print axioms native_identity_domain
#print axioms contextual_identity
#print axioms strict_fiber_binder
end Omega.FormationTyping.BinderTransport
