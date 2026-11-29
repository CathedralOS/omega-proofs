import Dependent

namespace Omega.IndexTyping.Preservation
open Omega.Dependent

-- The existing judgment's two conversion rules use root contraction only.
-- A root redex has one contractum, and a Pi is never such a redex.
inductive Root : Tm n → Tm n → Prop where
  | beta : Root (.app (.lam D b) a) (plug a b)

inductive Steps (r : α → α → Prop) : α → α → Prop where
  | refl (x) : Steps r x x
  | next : r x y → Steps r y z → Steps r x z

theorem root_deterministic (first : Root x y) (second : Root x z) : y = z := by
  cases first
  cases second
  rfl

theorem pi_terminal (h : Steps Root (.pi A B) t) : t = .pi A B := by
  cases h with
  | refl => rfl
  | next step _ => cases step

theorem keep_pi (before : Steps Root x (.pi A B)) (step : Root x y) :
    Steps Root y (.pi A B) := by
  cases before with
  | refl => cases step
  | next first tail => exact root_deterministic first step ▸ tail

-- This is the untyped envelope of convDown and convUp. There is no
-- congruence rule under Pi in the existing Dependent.HasType judgment.
inductive RootEq : Tm n → Tm n → Prop where
  | refl : RootEq A A
  | beta : RootEq (.app (.lam D b) a) (plug a b)
  | symm : RootEq A B → RootEq B A
  | trans : RootEq A B → RootEq B C → RootEq A C

theorem reaches_pi (convert : RootEq X Y) :
    Steps Root X (.pi D C) ↔ Steps Root Y (.pi D C) := by
  induction convert with
  | refl => exact Iff.rfl
  | beta => exact ⟨fun before => keep_pi before .beta, fun after => .next .beta after⟩
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second

theorem pi_injective (convert : RootEq (.pi A B) (.pi C D)) : A = C ∧ B = D := by
  have endEq := pi_terminal ((reaches_pi convert).mp (.refl _))
  cases endEq
  exact ⟨rfl,rfl⟩

def Origin (u : Nat) (Γ : Ctx n) (D : Tm n) (b : Tm (n+1)) (T : Tm n) : Prop :=
  ∃ C kd i kc j, HasType u Γ D (.univ kd i) ∧ HasType u (.ext Γ D) C (.univ kc j) ∧
    HasType u (.ext Γ D) b C ∧ Steps Root T (.pi D C)

-- Conversions may hide the Pi behind an arbitrarily long chain of typed
-- expansions and contractions. Follow the same unique root reduct back to it.
theorem lambda_origin (h : HasType u Γ t T) : ∀ {D b}, t = .lam D b → Origin u Γ D b T := by
  induction h with
  | var | sort | pi | app => intro _ _ eq; cases eq
  | lam dom cod body _ _ _ =>
    intro D b eq
    cases eq
    exact ⟨_,_,_,_,_,dom,cod,body,.refl _⟩
  | convDown _ _ _ _ _ _ _ ih =>
    intro D b eq
    obtain ⟨C,kd,i,kc,j,dom,cod,body,path⟩ := ih eq
    exact ⟨C,kd,i,kc,j,dom,cod,body,keep_pi path .beta⟩
  | convUp _ _ _ _ _ _ _ ih =>
    intro D b eq
    obtain ⟨C,kd,i,kc,j,dom,cod,body,path⟩ := ih eq
    exact ⟨C,kd,i,kc,j,dom,cod,body,.next .beta path⟩

theorem lambda_pi (h : HasType u Γ (.lam D t) (.pi A B)) :
    D = A ∧ (∃ kd i kc j, HasType u Γ A (.univ kd i) ∧
      HasType u (.ext Γ A) B (.univ kc j) ∧ HasType u (.ext Γ A) t B) := by
  obtain ⟨C,kd,i,kc,j,dom,cod,body,path⟩ := lambda_origin h rfl
  cases pi_terminal path
  exact ⟨rfl,kd,i,kc,j,dom,cod,body⟩

-- The weak-head evaluator contracts a ready application, or steps inside its
-- function. Arguments, annotations and binder bodies are left where they are.
inductive WhStep : Tm n → Tm n → Prop where
  | beta : WhStep (.app (.lam D b) a) (plug a b)
  | function : WhStep f f' → WhStep (.app f a) (.app f' a)

private theorem typed_one (h : HasType u Γ a A) : TypedSub u (.ext Γ A) Γ (one a) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change HasType u Γ a (plug a (wk A))
    rwa [plug_wk]
  · change HasType u Γ (.var j) (plug a (wk (Γ.get j)))
    rw [plug_wk]
    exact .var _

theorem wh_preservation (h : HasType u Γ t A) : ∀ {t'}, WhStep t t' → HasType u Γ t' A := by
  induction h with
  | var | sort | pi | lam => intro _ step; cases step
  | app fn arg ihFn _ =>
    intro t' step
    cases step with
    | beta =>
      obtain ⟨eq,_,_,_,_,_,_,body⟩ := lambda_pi fn
      cases eq
      exact substitution body (one _) _ (typed_one arg)
    | function reduce => exact .app (ihFn reduce) arg
  | convDown dom fam arg _ _ _ _ ih =>
    intro _ step
    exact .convDown dom fam arg (ih step)
  | convUp dom fam arg _ _ _ _ ih =>
    intro _ step
    exact .convUp dom fam arg (ih step)

theorem wh_steps_preservation (steps : Steps WhStep t t') (typing : HasType u Γ t A) :
    HasType u Γ t' A := by
  induction steps with
  | refl => exact typing
  | next step _ ih => exact ih (wh_preservation typing step)

theorem wh_spine {f f' : Tm n} (step : WhStep f f') (args : List (Tm n)) :
    WhStep (args.foldl Tm.app f) (args.foldl Tm.app f') := by
  induction args generalizing f f' with
  | nil => exact step
  | cons _ _ ih => exact ih (.function step)

theorem spine_preservation (args : List (Tm n)) (step : WhStep f f')
    (typed : HasType u Γ (args.foldl Tm.app f) T) : HasType u Γ (args.foldl Tm.app f') T :=
  wh_preservation typed (wh_spine step args)

theorem wh_deterministic (a : WhStep t t₁) : ∀ {t₂}, WhStep t t₂ → t₁ = t₂ := by
  induction a with
  | beta =>
    intro _ b; cases b with
    | beta => rfl
    | function h => cases h
  | function h ih =>
    intro _ b; cases b with
    | beta => cases h
    | function other => rw [ih other]

#print axioms root_deterministic
#print axioms pi_terminal
#print axioms reaches_pi
#print axioms pi_injective
#print axioms lambda_origin
#print axioms lambda_pi
#print axioms wh_preservation
#print axioms wh_steps_preservation
#print axioms spine_preservation
#print axioms wh_deterministic
end Omega.IndexTyping.Preservation
