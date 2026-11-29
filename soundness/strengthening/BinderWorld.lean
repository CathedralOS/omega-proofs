import SemanticReduction

namespace Omega.Consistency.BinderWorld
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Omega.IndexTyping Omega.Consistency
open SemanticTyping
variable [w : World]

-- Each local carries the formation of its own type. A contextual comparison
-- inside a binder annotation may have established that formation.
structure Locals (u : Nat) (Γ : Ctx n) : Prop where
  lookup : ∀ i, ∃ k l, Typed u Γ (Γ.get i) (.univ k l)
  scope : ContextScoped u Γ

theorem Locals.ordinary (ctx : Declarative.Formed u Γ) : Locals u Γ :=
  ⟨fun i => by obtain ⟨_,_,t⟩ := ctx.lookup i; exact ⟨_,_,.of_ordinary t⟩,ctx.scope⟩

theorem Locals.extend {Γ : Ctx n} (ctx : Locals u Γ) (t : Typed u Γ A (.univ k l)) (s : Scoped u A) :
    Locals u (.ext Γ A) := by
  constructor
  · refine Fin.cases ⟨_,_,t.weaken A⟩ (fun i => ?_)
    obtain ⟨_,_,type⟩ := ctx.lookup i
    exact ⟨_,_,type.weaken A⟩
  · exact Fin.cases (scoped_ren _ Fin.succ s) (fun i => scoped_ren _ Fin.succ (ctx.scope i))

structure Inferred (u : Nat) (Γ : Ctx n) (t T : Tm n) : Prop where
  typed : Typed u Γ t T
  sorted : ∃ k l, Typed u Γ T (.univ k l)
  subjectScope : Scoped u t
  resultScope : Scoped u T

private abbrev Correct (u : Nat) (Γ : Ctx n) (t : Tm n) (r : FormationTyping.Result n) :=
  ∀ {T left}, r = some (T,left) → Inferred u Γ t T

private theorem sort_result (correct : Correct u Γ t result) (ok : asSort result = some (k,l,left)) :
    Typed u Γ t (.univ k l) ∧ Scoped u t ∧ l.Scoped u := by
  cases h : result with
  | none => simp [asSort,h] at ok
  | some p =>
    obtain ⟨T,budget⟩ := p
    have got := correct h
    cases norm : Head.run budget T [] with
    | none => simp [asSort,h,norm] at ok
    | some p =>
      obtain ⟨v,more⟩ := p
      cases v with
      | univ kind lev =>
        simp [asSort,h,norm] at ok
        obtain ⟨rfl,rfl,rfl⟩ := ok
        exact ⟨.convert got.typed (.core (.beta (ParamAgreement.run_compatible norm))),got.subjectScope,
          head_scoped norm got.resultScope⟩
      | var | pi | lam | app => simp [asSort,h,norm] at ok

private theorem infer_sound (ops : Other) (apps : ∀ {n} (Δ : Ctx n) (f x : Tm n) fuel,
    Locals u Δ → Correct u Δ (.app f x) (ops.infer Δ (.app f x) fuel))
    (t : Tm n) (Γ : Ctx n) (ctx : Locals u Γ) (fuel : Nat) : Correct u Γ t (infer ops u Γ t fuel) := by
  induction t generalizing fuel with
  | var i => intro T left ok; cases ok; exact ⟨.var i,ctx.lookup i,trivial,ctx.scope i⟩
  | univ k l =>
    intro T left ok
    cases h : inScope u l with
    | false => simp [infer,h] at ok
    | true =>
      have valid := (scope_check l).mp h
      cases su : successor l with
      | none => simp [infer,h,su] at ok
      | some s =>
        simp [infer,h,su] at ok
        obtain ⟨rfl,rfl⟩ := ok
        have ss := successor_scoped valid su
        exact ⟨.convert (.sort valid) (.core (.level (fun ρ => (successor_denote ρ su).symm))),
          ⟨_,_,.sort ss⟩,valid,ss⟩
  | app f x => exact apps Γ f x fuel ctx
  | lam A b dom body =>
    intro T left ok
    cases a : asSort (infer ops u Γ A fuel) with
    | none => simp [infer,a] at ok
    | some p =>
      obtain ⟨_,_,afterDomain⟩ := p
      obtain ⟨d,sc,_⟩ := sort_result (dom _ ctx _) a
      cases r : infer ops u (.ext Γ A) b afterDomain with
      | none => simp [infer,a,r] at ok
      | some p =>
        obtain ⟨B,last⟩ := p
        simp [infer,a,r] at ok
        obtain ⟨rfl,rfl⟩ := ok
        have bt := body _ (ctx.extend d sc) _ r
        obtain ⟨_,_,sort⟩ := bt.sorted
        exact ⟨.lam d sort bt.typed,⟨_,_,.pi d sort⟩,⟨sc,bt.subjectScope⟩,sc,bt.resultScope⟩
  | pi A B dom cod =>
    intro T left ok
    cases a : asSort (infer ops u Γ A fuel) with
    | none => simp [infer,a] at ok
    | some p =>
      obtain ⟨_,i,next⟩ := p
      obtain ⟨d,sc,si⟩ := sort_result (dom _ ctx _) a
      cases b : asSort (infer ops u (.ext Γ A) B next) with
      | none => simp [infer,a,b] at ok
      | some p =>
        obtain ⟨_,j,_⟩ := p
        obtain ⟨c,bc,sj⟩ := sort_result (cod _ (ctx.extend d sc) _) b
        simp [infer,a,b] at ok
        obtain ⟨rfl,rfl⟩ := ok
        have ss := maximum_scoped si sj
        exact ⟨.convert (.pi d c) (.core (.level (fun ρ => (maximum_denote ρ _ _).symm))),
          ⟨_,_,.sort ss⟩,⟨sc,bc⟩,ss⟩

private def Parts (u : Nat) (Γ : Ctx n) : Tm n → Prop
  | .pi A B => ∃ k l, Typed u (.ext Γ A) B (.univ k l)
  | _ => True

theorem pi_codomain (d : Typed u Γ t T) : Parts u Γ t := by
  induction d with
  | pi _ cod _ _ => exact ⟨_,_,cod⟩
  | convert _ _ ih => exact ih
  | var | app | sort | lam => trivial

private theorem apply_sound (r : Ordinary.Engine) (child : ∀ {n} (Γ : Ctx n) (t : Tm n) fuel,
    Locals u Γ → Correct u Γ t (r Γ t fuel)) (ctx : Locals u Γ)
    (ok : Ordinary.applyCheck @r (ConversionDecision.decision steps) Γ f a fuel = some (T,last)) :
    Inferred u Γ (.app f a) T := by
  unfold Ordinary.applyCheck at ok
  obtain ⟨⟨F,r₁⟩,found,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨head,r₂⟩,norm,tail⟩ := Option.bind_eq_some_iff.mp tail
  cases head with
  | var | univ | app | lam => cases tail
  | pi A B =>
    obtain ⟨⟨C,r₃⟩,fa,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨k,l,r₄⟩,_,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨rest,eq,out⟩ := Option.bind_eq_some_iff.mp tail
    cases out
    have fn := child _ _ _ ctx found
    have arg := child _ _ _ ctx fa
    have piScope := head_scoped norm fn.resultScope
    have changed := (ConversionDecision.decision_trace eq).equal
    have aA := Typed.convert arg.typed (.core changed)
    obtain ⟨_,_,sf⟩ := fn.sorted
    obtain ⟨_,_,cod⟩ := pi_codomain (reduce_head norm sf)
    exact ⟨.app (.convert fn.typed (.core (.beta (ParamAgreement.run_compatible norm)))) aA,
      ⟨_,_,cod.substitute (single aA)⟩,⟨fn.subjectScope,arg.subjectScope⟩,
      scoped_sub _ (one _) piScope.2 (Fin.cases arg.subjectScope (fun _ => trivial))⟩

theorem ordinary_engine (steps u depth : Nat) {Γ : Ctx n} (ctx : Locals u Γ)
    (ok : Ordinary.engine u (ConversionDecision.decision steps) depth Γ t start = some (T,last)) :
    Inferred u Γ t T := by
  induction depth generalizing n start last with
  | zero => contradiction
  | succ depth ih =>
    unfold Ordinary.engine at ok
    apply infer_sound _ ?_ t Γ ctx start ok
    intro m Δ f x fuel scope R left app
    exact apply_sound (@Ordinary.engine u (ConversionDecision.decision steps) depth)
      (fun γ _ _ formed _ _ h => ih (Γ:=γ) formed h) scope app

#print axioms ordinary_engine
end Omega.Consistency.BinderWorld
