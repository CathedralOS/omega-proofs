import DeclarativeRegularity
import PiEquality

namespace Omega.FormationTyping.Declarative
open Omega.Dependent Omega.IndexTyping

/-- A lambda can pass through many conversions before being applied. Its
    body still has the introduction rule's type in the annotated context. -/
private def LambdaOrigin (u : Nat) (Γ : Ctx n) (t T : Tm n) : Prop :=
  match t with
  | .lam D b => ∃ C, Sorted u Γ D ∧ Derives u (.ext Γ D) b C ∧ Equal (.pi D C) T
  | _ => True

private theorem lambda_origin (typed : Derives u Γ t T) : LambdaOrigin u Γ t T := by
  induction typed with
  | lam domain _ body _ _ _ => exact ⟨_,⟨_,_,domain⟩,body,.beta .refl⟩
  | @convert _ Γ t _ _ _ _ _ eq _ old _ =>
    cases t with
    | lam D b =>
      obtain ⟨C,domain,body,earlier⟩ := old
      exact ⟨C,domain,body,earlier.trans eq⟩
    | var | univ | app | pi => trivial
  | var | sort | pi | app => trivial

theorem lambda_parts (typed : Derives u Γ (.lam P b) T) :
    ∃ C, Sorted u Γ P ∧ Derives u (.ext Γ P) b C ∧ Equal (.pi P C) T := lambda_origin typed

private theorem substitute_body (body : Derives u (.ext Γ D) b C) (arg : Derives u Γ a D) :
    Derives u Γ (plug a b) (plug a C) := by
  apply substitute body (one a) Γ
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Derives u Γ a (plug a (wk D))
    rwa [plug_wk]
  · change Derives u Γ (.var _) (plug a (wk (Γ.get j)))
    rw [plug_wk]
    exact .var j

/-- Convert the argument back to the lambda's introduction domain before
    substitution. Convert the substituted result forward to the type chosen
    by the application rule, whose formation comes from function regularity. -/
private theorem beta_preserves (ctx : Formed u Γ)
    (fn : Derives u Γ (.lam D b) (.pi A B)) (arg : Derives u Γ a A) :
    Derives u Γ (plug a b) (plug a B) := by
  obtain ⟨C,⟨_,_,domain⟩,body,eq⟩ := lambda_origin fn
  obtain ⟨domains,codomains⟩ := PiEquality.pi_injective eq
  obtain ⟨_,_,sortedPi⟩ := regularity ctx fn
  obtain ⟨_,_,family⟩ := (pi_parts sortedPi).2
  exact .convert (substitute_body body (.convert arg domains.symm domain))
    (codomains.subst (one a)) (applied_family family arg)

theorem wh_preserves (ctx : Formed u Γ) (typed : Derives u Γ t T) :
    ∀ {h}, Preservation.WhStep t h → Derives u Γ h T := by
  induction typed with
  | var | sort | pi | lam => intro _ step; cases step
  | app fn arg funStep _ =>
    intro h step
    cases step with
    | beta => exact beta_preserves ctx fn arg
    | function first => exact .app (funStep ctx first) arg
  | convert _ eq target prior _ =>
    intro _ step
    exact .convert (prior ctx step) eq target

theorem steps_preserve (ctx : Formed u Γ) (typed : Derives u Γ t T)
    (steps : Head.Reductions count t h) : Derives u Γ h T := by
  induction steps with
  | done => exact typed
  | step first _ rest => exact rest (wh_preserves ctx typed first)

theorem head_preserves (ctx : Formed u Γ) (typed : Derives u Γ t T)
    (ok : Head.run fuel t [] = some (h,left)) : Derives u Γ h T :=
  steps_preserve ctx typed (Head.budget_and_steps _ _ _ ok).2

theorem at_exposed_type (formed : Formed u Γ) (typed : Derives u Γ f F)
    (expose : Head.run fuel F [] = some (ty,left)) : Derives u Γ f ty := by
  obtain ⟨_,_,sort⟩ := regularity formed typed
  exact .convert typed (.beta (ParamAgreement.run_compatible expose)) (head_preserves formed sort expose)

#print axioms wh_preserves
#print axioms steps_preserve
#print axioms head_preserves
end Omega.FormationTyping.Declarative
