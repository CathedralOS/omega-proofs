import FunctionEtaCertificate

namespace Omega.FormationTyping
open Omega.Dependent Declarative

-- Every replacement has the type of the original binding after applying the
-- same substitution. Passing beneath a binder keeps its new variable fresh.
def TypedEnvironment (u : Nat) (Γ : Ctx m) (Δ : Ctx n) (σ : Sub m n) : Prop :=
  ∀ i, Derives u Δ (σ i) (sub σ (Γ.get i))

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

namespace FunctionEtaCertificate

theorem Checked.regularity (ctx : Formed u Γ) (proof : Checked u Γ t T) : Sorted u Γ T := by
  cases proof with
  | base d => exact Declarative.regularity ctx d
  | convert _ e => exact ⟨_,_,e.typed.2⟩
  | coreConvert _ _ formed => exact ⟨_,_,formed⟩
  | lam dom cod _ => exact ⟨_,_,.pi dom cod⟩

theorem Checked.substitute {Γ : Ctx m} (proof : Checked u Γ t T) (σ : Sub m n) (Δ : Ctx n)
    (env : TypedEnvironment u Γ Δ σ) : Checked u Δ (sub σ t) (sub σ T) := by
  induction proof generalizing n with
  | base d => exact .base (Declarative.substitute d _ _ env)
  | convert _ e ih => exact .convert (ih _ _ env) (e.substitute _ _ env)
  | coreConvert _ eq target ih => exact .coreConvert (ih _ _ env) (eq.subst _) (Declarative.substitute target _ _ env)
  | lam dom cod _ ih =>
    exact .lam (Declarative.substitute dom _ _ env)
      (Declarative.substitute cod _ _ (env.under _)) (ih _ _ (env.under _))

end FunctionEtaCertificate

#print axioms FunctionEta.fresh_substitute
#print axioms FunctionEta.Converts.substitute
#print axioms FunctionEtaCertificate.Checked.regularity
#print axioms FunctionEtaCertificate.Checked.substitute
end Omega.FormationTyping
