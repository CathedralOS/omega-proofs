import FunctionEtaCertificate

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
  | known eq => exact .known (eq.substitute _ _ env)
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

end Contextual

namespace FunctionEtaCertificate

theorem Checked.regularity (ctx : Formed u Γ) (proof : Checked u Γ t T) : Sorted u Γ T :=
  Contextual.has_sorted ctx proof

theorem Checked.substitute {Γ : Ctx m} (proof : Checked u Γ t T) (σ : Sub m n) (Δ : Ctx n)
    (env : TypedEnvironment u Γ Δ σ) : Checked u Δ (sub σ t) (sub σ T) :=
  Contextual.Judgment.substitute proof σ Δ env

end FunctionEtaCertificate

#print axioms FunctionEta.fresh_substitute
#print axioms FunctionEta.Converts.substitute
#print axioms Contextual.Judgment.substitute
#print axioms FunctionEtaCertificate.Checked.regularity
#print axioms FunctionEtaCertificate.Checked.substitute
end Omega.FormationTyping
