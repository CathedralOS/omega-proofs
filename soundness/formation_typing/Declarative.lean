import LevelScope
import FormationLevels
import ParamAgreement

namespace Omega.FormationTyping.Declarative
open Omega.Dependent Omega.FormationLevels Omega.IndexTyping

-- Definitional equality of the dependent-function fragment. Universe equality
-- quantifies over all valuations and preserves the sort's relevance.
inductive Equal : {n : Nat} → Tm n → Tm n → Prop where
  | beta : ParamAgreement.Beta t t' → Equal t t'
  | level : (∀ ρ, denote ρ a = denote ρ b) → Equal (.univ k a) (.univ k b)
  | symm : Equal a b → Equal b a
  | trans : Equal a b → Equal b c → Equal a c
  | pi : Equal a b → Equal c d → Equal (.pi a c) (.pi b d)
  | lam : Equal a b → Equal c d → Equal (.lam a c) (.lam b d)
  | app : Equal f g → Equal a b → Equal (.app f a) (.app g b)

-- These rules mention neither inference, its output, nor its fuel.
inductive Derives (u : Nat) : {n : Nat} → Ctx n → Tm n → Tm n → Prop where
  | var (i : Fin n) : Derives u Γ (.var i) (Γ.get i)
  | sort : l.Scoped u → Derives u Γ (.univ k l) (.univ .relevant (.next l))
  | pi : Derives u Γ A (.univ kd i) → Derives u (.ext Γ A) B (.univ kc j) →
      Derives u Γ (.pi A B) (.univ kc (.join i j))
  | lam : Derives u Γ A (.univ kd i) → Derives u (.ext Γ A) B (.univ kc j) →
      Derives u (.ext Γ A) t B → Derives u Γ (.lam A t) (.pi A B)
  | app : Derives u Γ f (.pi A B) → Derives u Γ a A → Derives u Γ (.app f a) (plug a B)
  | convert : Derives u Γ t A → Equal A B → Derives u Γ B (.univ k l) → Derives u Γ t B

private theorem Equal.rename {a b : Tm m} (p : Equal a b) (ρ : Ren m n) :
    Equal (ren ρ a) (ren ρ b) := by
  induction p generalizing n with
  | beta b => exact .beta (b.rename ρ)
  | level eq => exact .level eq
  | symm _ ih => exact (ih _).symm
  | trans _ _ ih jh => exact .trans (ih _) (jh _)
  | pi _ _ ih jh => exact .pi (ih _) (jh _)
  | lam _ _ ih jh => exact .lam (ih _) (jh _)
  | app _ _ ih jh => exact .app (ih _) (jh _)

theorem Equal.subst {a b : Tm m} (p : Equal a b) (σ : Sub m n) :
    Equal (sub σ a) (sub σ b) := by
  induction p generalizing n with
  | beta b => exact .beta (b.substitute σ)
  | level eq => exact .level eq
  | symm _ ih => exact (ih _).symm
  | trans _ _ ih jh => exact .trans (ih _) (jh _)
  | pi _ _ ih jh => exact .pi (ih _) (jh _)
  | lam _ _ ih jh => exact .lam (ih _) (jh _)
  | app _ _ ih jh => exact .app (ih _) (jh _)

theorem rename {Γ : Ctx m} (typed : Derives u Γ t A) (ρ : Ren m n) (Δ : Ctx n)
    (h : TypedRen Γ Δ ρ) : Derives u Δ (ren ρ t) (ren ρ A) := by
  induction typed generalizing n with
  | var i => rw [← h]; exact .var _
  | sort sc => exact .sort sc
  | pi _ _ ih jh => exact .pi (ih _ _ h) (jh _ _ (h.under _))
  | lam _ _ _ ih jh kh => exact .lam (ih _ _ h) (jh _ _ (h.under _)) (kh _ _ (h.under _))
  | app _ _ ih jh => rw [ren_plug]; exact .app (ih _ _ h) (jh _ _ h)
  | convert _ eq _ ih jh => exact .convert (ih _ _ h) (eq.rename _) (jh _ _ h)

private def Env (u : Nat) (Γ : Ctx m) (Δ : Ctx n) (σ : Sub m n) :=
  ∀ i, Derives u Δ (σ i) (sub σ (Γ.get i))

private theorem Env.under {Γ : Ctx m} {Δ : Ctx n} {σ : Sub m n} (h : Env u Γ Δ σ) (A : Tm m) :
    Env u (.ext Γ A) (.ext Δ (sub σ A)) (upS σ) := by
  have shift (v : Tm _) : sub (upS σ) (wk v) = wk (sub σ v) := by simp only [wk,sub_ren,ren_sub]; rfl
  refine Fin.cases ?_ (fun j => ?_)
  · change Derives u _ (.var 0) (sub (upS σ) (wk A))
    rw [shift]; exact .var _
  · change Derives u _ (wk (σ j)) (sub (upS σ) (wk (Γ.get j)))
    rw [shift]; exact rename (h _) Fin.succ _ (fun _ => rfl)

theorem under_substitution {Γ : Ctx m} {Δ : Ctx n} {σ : Sub m n}
    (h : ∀ i, Derives u Δ (σ i) (sub σ (Γ.get i))) (A : Tm m) :
    ∀ i, Derives u (.ext Δ (sub σ A)) (upS σ i) (sub (upS σ) ((Ctx.ext Γ A).get i)) :=
  Env.under h A

theorem substitute {Γ : Ctx m} (typed : Derives u Γ t A) (σ : Sub m n) (Δ : Ctx n)
    (h : ∀ i, Derives u Δ (σ i) (sub σ (Γ.get i))) : Derives u Δ (sub σ t) (sub σ A) := by
  change Env u Γ Δ σ at h
  induction typed generalizing n with
  | var i => exact h i
  | sort sc => exact .sort sc
  | pi _ _ ih jh => exact .pi (ih _ _ h) (jh _ _ (Env.under h _))
  | lam _ _ _ ih jh kh => exact .lam (ih _ _ h) (jh _ _ (Env.under h _)) (kh _ _ (Env.under h _))
  | app _ _ ih jh => rw [sub_plug]; exact .app (ih _ _ h) (jh _ _ h)
  | convert _ eq _ ih jh => exact .convert (ih _ _ h) (eq.subst _) (jh _ _ h)

theorem applied_family (fam : Derives u (.ext Γ A) B (.univ k l)) (arg : Derives u Γ a A) :
    Derives u Γ (plug a B) (.univ k l) := by
  apply substitute fam (one a) Γ
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Derives u Γ a (plug a (wk A))
    rwa [plug_wk]
  · change Derives u Γ (.var _) (plug a (wk (Γ.get j)))
    rw [plug_wk]; exact .var j

theorem from_original (h : HasType u Γ t T) (ctx : ContextScoped u Γ) : Derives u Γ t T := by
  induction h with
  | var i => exact .var i
  | sort sc => exact .sort sc
  | pi dom _ ih jh => exact .pi (ih ctx) (jh (scoped_ext ctx (scoped_typing dom ctx).1))
  | lam dom _ _ ih jh kh =>
    have ext := scoped_ext ctx (scoped_typing dom ctx).1
    exact .lam (ih ctx) (jh ext) (kh ext)
  | app _ _ ih jh => exact .app (ih ctx) (jh ctx)
  | convDown dom _ _ _ _ ihFam ihArg ihTerm =>
    have ext := scoped_ext ctx (scoped_typing dom ctx).1
    exact .convert (ihTerm ctx) (.beta .contract) (applied_family (ihFam ext) (ihArg ctx))
  | convUp dom fam _ _ ihDom ihFam ihArg ihTerm =>
    have ext := scoped_ext ctx (scoped_typing dom ctx).1
    have sc := (scoped_typing fam ext).2
    exact .convert (ihTerm ctx) (.beta (.symm .contract)) (.app (.lam (ihDom ctx) (.sort sc) (ihFam ext)) (ihArg ctx))

#print axioms substitute
#print axioms from_original
end Omega.FormationTyping.Declarative
