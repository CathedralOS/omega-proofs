import ConversionDecision

namespace Omega.FormationTyping.EngineExample
open Omega.Dependent Omega.FormationTyping.Declarative Omega.FormationTyping.ConversionDecision

private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev V : Tm n := .univ .relevant (.lit 1)
private abbrev check := @Ordinary.engine 0 (decision 12) 12

-- Two beta steps expose the function type. A different beta step exposes
-- the argument's type during conversion. Both computations share one budget.
private abbrev hiddenPi : Tm n := .app (.app (.lam V (.lam V (.pi (.var 1) (.var 2)))) U) U
private abbrev hiddenU : Tm n := .app (.lam V (.var 0)) U
private abbrev oneFn : Ctx 1 := .ext .empty hiddenPi
private abbrev Γ : Ctx 2 := .ext oneFn hiddenU
private abbrev call : Tm 2 := .app (.var 1) (.var 0)

private theorem checked {Γ : Ctx n} (formed : Formed 0 Γ) (ok : check Γ t fuel = some (T,left)) :
    Derives 0 Γ t T := (ordinary_engine_sound 12 0 12 Γ t fuel formed ok).1

theorem formed_context : Formed 0 Γ := by
  have f : Derives 0 .empty hiddenPi V := checked .empty (fuel := 0) (left := 0) rfl
  have a : Derives 0 oneFn hiddenU V := checked (.ext .empty f) (fuel := 0) (left := 0) rfl
  exact .ext (.ext .empty f) a

theorem application_checked : check Γ call 3 = some (U,0) ∧ Derives 0 Γ call U :=
  ⟨rfl,checked formed_context (fuel := 3) (left := 0) rfl⟩

theorem spent_budget : check Γ call 2 = none := rfl
theorem wrong_domain : check Γ (.app (.var 1) U) 3 = none := rfl

-- The second argument must inhabit the type supplied as the first argument.
private abbrev polyId : Tm 0 := .lam V (.lam (.var 0) (.var 0))

theorem dependent_domain :
    check (.empty : Ctx 0) (.app polyId U) 0 = some (.pi U U,0) ∧
    check (.empty : Ctx 0) (.app (.app polyId U) U) 0 = none := ⟨rfl,rfl⟩

#print axioms formed_context
#print axioms application_checked
#print axioms spent_budget
#print axioms wrong_domain
#print axioms dependent_domain
end Omega.FormationTyping.EngineExample
