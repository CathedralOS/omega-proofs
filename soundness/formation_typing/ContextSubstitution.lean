import Coherence

namespace Omega.FormationTyping
open Omega.Dependent Declarative

-- Every replacement has the type of the original binding after applying the
-- same substitution. Passing beneath a binder keeps its new variable fresh.
abbrev TypedEnvironment (u : Nat) (Γ : Ctx m) (Δ : Ctx n) (σ : Sub m n) :=
  Coherence.Native u Γ Δ σ

theorem TypedEnvironment.under {Γ : Ctx m} {Δ : Ctx n} {σ : Sub m n} (h : TypedEnvironment u Γ Δ σ) (A : Tm m) :
    TypedEnvironment u (.ext Γ A) (.ext Δ (sub σ A)) (upS σ) :=
  Declarative.under_substitution h A

namespace FunctionEta

theorem fresh_substitute (f : Tm m) (σ : Sub m n) :
    sub (upS σ) (freshApp f) = freshApp (sub σ f) := by
  simp only [freshApp,sub,wk,sub_ren,ren_sub]
  rfl

theorem Converts.substitute {Γ : Ctx m} (eq : Converts u Γ a b T) (σ : Sub m n) (Δ : Ctx n)
    (env : TypedEnvironment u Γ Δ σ) :
    Converts u Δ (sub σ a) (sub σ b) (sub σ T) := by
  induction eq generalizing n with
  | core a b e => exact .core (Declarative.substitute a _ _ env) (Declarative.substitute b _ _ env) (e.subst _)
  | symm _ ih => exact (ih _ _ env).symm
  | trans _ _ ih jh => exact (ih _ _ env).trans (jh _ _ env)
  | atType _ e formed ih => exact .atType (ih _ _ env) (e.subst _) (Declarative.substitute formed _ _ env)
  | strict sort a b =>
    exact .strict (Declarative.substitute sort _ _ env)
      (Declarative.substitute a _ _ env) (Declarative.substitute b _ _ env)
  | eta f sorted expanded =>
    have fresh := Declarative.substitute expanded _ _ env
    simp only [sub,fresh_substitute] at fresh ⊢
    exact .eta (Declarative.substitute f _ _ env) (Declarative.substitute sorted _ _ env) fresh
  | lam a b _ ih =>
    exact .lam (Declarative.substitute a _ _ env)
      (Declarative.substitute b _ _ (env.under _)) (ih _ _ (env.under _))
  | app _ _ right ih jh =>
    rw [sub_plug]
    have typed := Declarative.substitute right _ _ env
    rw [sub_plug] at typed
    exact .app (ih _ _ env) (jh _ _ env) typed

end FunctionEta

namespace Contextual

def Claim.substitute (σ : Sub m n) : Claim m → Claim n
  | .typing t T => .typing (sub σ t) (sub σ T)
  | .conversion a b T => .conversion (sub σ a) (sub σ b) (sub σ T)

theorem Judgment.substitute {Γ : Ctx m} (proof : Judgment u Γ claim) (σ : Sub m n) (Δ : Ctx n)
    (env : TypedEnvironment u Γ Δ σ) : Judgment u Δ (claim.substitute σ) := by
  induction proof generalizing n with
  | base d => exact .base (Declarative.substitute d _ _ env)
  | convert _ _ target ih jh => exact .convert (ih _ _ env) (jh _ _ env) (Declarative.substitute target _ _ env)
  | coreConvert _ eq target ih => exact .coreConvert (ih _ _ env) (eq.subst _) (Declarative.substitute target _ _ env)
  | lam dom cod _ ih =>
    exact .lam (Declarative.substitute dom _ _ env)
      (Declarative.substitute cod _ _ (env.under _)) (ih _ _ (env.under _))
  | applyValue _ _ result lhs rhs =>
    have required := Declarative.substitute result _ _ env
    simp only [sub_plug] at required
    simp only [Claim.substitute,sub,sub_plug]
    exact .applyValue (lhs _ _ env) (rhs _ _ env) required
  | known eq => exact .known (eq.substitute _ _ env)
  | betaEq _ _ same lhs rhs => exact .betaEq (lhs _ _ env) (rhs _ _ env) (same.substitute _)
  | etaEq _ target _ left right =>
    have returned := right _ _ env
    simp only [Claim.substitute,sub,FunctionEta.fresh_substitute] at returned ⊢
    exact .etaEq (left _ _ env) (Declarative.substitute target _ _ env) returned
  | lambdaEq dom cod _ ih =>
    exact .lambdaEq (Declarative.substitute dom _ _ env)
      (Declarative.substitute cod _ _ (env.under _)) (ih _ _ (env.under _))
  | strict sort _ _ ih jh => exact .strict (Declarative.substitute sort _ _ env) (ih _ _ env) (jh _ _ env)
  | symm _ ih => exact .symm (ih _ _ env)
  | trans _ _ ih jh => exact .trans (ih _ _ env) (jh _ _ env)
  | transportEq _ _ target ih jh =>
    exact .transportEq (ih _ _ env) (jh _ _ env) (Declarative.substitute target _ _ env)
  | app _ _ _ _ funs args left right =>
    have lt := left _ _ env
    have rt := right _ _ env
    simp only [Claim.substitute,sub,sub_plug] at lt rt ⊢
    exact .app (funs _ _ env) (args _ _ env) lt rt
  | atType _ eq target ih => exact .atType (ih _ _ env) (eq.subst _) (Declarative.substitute target _ _ env)

private theorem underBinder (t : Tm n) : sub (fun i => Tm.var (Fin.succ i)) t = wk t := by
  simpa only [sub_vars,Function.comp_def,ren,wk] using (ren_sub t Tm.var (@Fin.succ n)).symm

private theorem extendBindings {Γ : Ctx n} (A : Tm n) :
    TypedEnvironment u Γ (.ext Γ A) (fun i => Tm.var (Fin.succ i)) := by
  intro i
  rw [underBinder]
  exact .var _

theorem Judgment.weakenTyping {Γ : Ctx n} (proof : Has u Γ t T) (A : Tm n) :
    Has u (.ext Γ A) (wk t) (wk T) := by
  have shifted := proof.substitute _ _ (extendBindings A)
  simpa only [Claim.substitute,underBinder] using shifted

theorem Judgment.weakenConversion {Γ : Ctx n} (proof : Same u Γ a b T) (A : Tm n) :
    Same u (.ext Γ A) (wk a) (wk b) (wk T) := by
  have shifted := proof.substitute _ _ (extendBindings A)
  simpa only [Claim.substitute,underBinder] using shifted

theorem Judgment.fresh {Γ : Ctx n} (term : Has u Γ f (.pi A B)) (formed : Sorted u Γ (.pi A B)) :
    Has u (.ext Γ A) (FunctionEta.freshApp f) B := by
  obtain ⟨_,_,checked⟩ := formed
  obtain ⟨_,_,cod⟩ := (pi_parts checked).2
  have lifted := term.weakenTyping A
  have domain : Has u (.ext Γ A) (.var 0) (wk A) := .base (.var 0)
  rw [← FunctionEta.cancel_fresh B] at cod ⊢
  exact Judgment.applyValue lifted domain cod

theorem Judgment.typedEta {Γ : Ctx n} (term : Has u Γ f (.pi A B)) (formed : Sorted u Γ (.pi A B)) :
    Same u Γ f (.lam A (FunctionEta.freshApp f)) (.pi A B) := by
  obtain ⟨_,_,checked⟩ := formed
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts checked
  exact .etaEq term checked (.lam dom cod (term.fresh ⟨_,_,checked⟩))

end Contextual

#print axioms FunctionEta.fresh_substitute
#print axioms FunctionEta.Converts.substitute
#print axioms Contextual.Judgment.substitute
#print axioms Contextual.Judgment.weakenTyping
#print axioms Contextual.Judgment.weakenConversion
#print axioms Contextual.Judgment.fresh
#print axioms Contextual.Judgment.typedEta
end Omega.FormationTyping
