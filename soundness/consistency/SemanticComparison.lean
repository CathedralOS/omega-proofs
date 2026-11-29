import SemanticReduction

namespace Omega.Consistency.SemanticComparison
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping RecursiveDecision NeutralOrigin
open SemanticTyping DependentPiInversion
open ContextualTrace (Start call_start after_heads)
variable [w : World]

-- A variable has its declared type. Following applications from that variable
-- compares two typings one Pi at a time, including each dependent result.
private theorem neutral_unique (n : Neutral t)
    (left : Typed u Γ t L) (right : Typed u Γ t R) : Change Γ L R := by
  induction n generalizing L R with
  | var i => exact .trans (variable_origin left).symm (variable_origin right)
  | app nf ih =>
    obtain ⟨A,B,f,x,l⟩ := application_origin left
    obtain ⟨D,C,g,_,r⟩ := application_origin right
    have cod := (ih f g).products.2
    exact .trans l.symm (.trans (cod.reindex (substitution_semantic (single x))) r)

private theorem left_parts (n : Neutral f)
    (typed : Typed u Γ (.app f x) T) (fn : Typed u Γ f (.pi A B)) :
    Typed u Γ x A ∧ Change Γ (plug x B) T := by
  obtain ⟨D,C,g,y,target⟩ := application_origin typed
  obtain ⟨dom,cod⟩  := (neutral_unique n g fn).products
  exact ⟨Typed.convert y dom,.trans (cod.reindex (substitution_semantic (single y))).symm target⟩

private def Compare (u : Nat) (Γ : Ctx n) (a b T : Tm n) := Typed u Γ a T → Typed u Γ b T → Checked u Γ a b T
-- A function prefix may only have its native type on the right. Keep the
-- induction result for each recorded argument until its domain is recovered.
private def Arguments : Trace u Γ a b T → Prop
  | .heads _ _ child => Arguments child
  | @Trace.application _ _ Γ _ _ _ _ A _ x y _ _ _ _ _ fn => Compare u Γ x y A ∧ Arguments fn
  | _ => True

private theorem application (formed : Declarative.Formed u Γ)
    (nf : Neutral f) (ng : Neutral g) (fn : Declarative.Derives u Γ f F)
    (e : Head.run fuel F [] = some (.pi A B,left)) (eqFn : Checked u Γ f g F) (args : Compare u Γ x y A)
    (ta : Typed u Γ (.app f x) T) (rb : Typed u Γ (.app g y) V) : Checked u Γ (.app f x) (.app g y) T := by
  have fPi := Declarative.at_exposed_type formed fn e
  obtain ⟨_,_,piSort⟩ := Declarative.regularity formed fPi
  have fs := eqFn.cast (.core (.beta (ParamAgreement.run_compatible e)))
  obtain ⟨xA,target⟩  := left_parts nf ta (Typed.of_ordinary fPi)
  obtain ⟨D,C,g,yD,_⟩ := application_origin rb
  obtain ⟨dom,cod⟩ := (neutral_unique ng fs.right g).products
  have yA := Typed.convert yD dom.symm
  have xy := args xA yA
  obtain ⟨_,⟨_,_,body⟩⟩ := Declarative.pi_parts piSort
  have result := (xy.index (Typed.of_ordinary body)).trans (cod.reindex (substitution_semantic (single yA)))
  exact (Checked.app fs xy (.app fs.left xA) (.convert (.app g yD) result.symm)).cast target

private theorem prefix_sound (formed : Declarative.Formed u Γ) (tr : Trace u Γ a b T)
    (na : Neutral a) (ib : Inert b) (stop : stopsStrict tr = false) (typed : Declarative.Derives u Γ a T)
    (other : Typed u Γ b V) (args : Arguments tr) : Checked u Γ a b T := by
  induction tr with
  | strict => contradiction
  | identical e => cases e; exact .coreEq (Typed.of_ordinary typed) (Typed.of_ordinary typed) (.beta .refl)
  | «variable» e => cases e; exact .coreEq (Typed.of_ordinary typed) (Typed.of_ordinary typed) (.beta .refl)
  | heads l r c ih =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((neutral_stable na _).symm.trans l))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((ib.stable _).symm.trans r))
    exact ih formed na ib stop typed other args
  | bothLambda | etaLeft => cases na
  | etaRight => cases ib
  | application fn e arg fns _ ih =>
    cases na with | app nf =>
     cases ib with | app ng =>
      have p := route_with_inert_right fns nf ng
      change stopsStrict fns = false at stop
      rw [stop] at p
      obtain ⟨_,_,g,_,_⟩ := application_origin other
      exact application formed nf (p.right_neutral nf) fn e (ih formed nf ng stop fn g args.2) args.1
        (Typed.of_ordinary typed) other

-- Strictness at an inner function prefix determines the result sort even
-- if only contextual typing is available for the last argument.
private theorem strict_app (formed : Declarative.Formed u Γ) (nf : Neutral f)
    (fn : Declarative.Derives u Γ f F) (s : Declarative.Derives u Γ F (.univ .strict l))
    (e : Head.run fuel F [] = some (.pi A B,left)) (ta : Typed u Γ (.app f x) T) (tb : Typed u Γ (.app g y) T) :
    Checked u Γ (.app f x) (.app g y) T := by
  have sorted := Declarative.head_preserves formed s e
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := Declarative.pi_parts sorted
  have kind := (PiEquality.univ_injective (Declarative.type_unique (.pi dom cod) sorted)).1
  cases kind
  obtain ⟨xA,result⟩  := left_parts nf ta (Typed.of_ordinary (Declarative.at_exposed_type formed fn e))
  have strict := (Typed.of_ordinary cod).substitute (single xA)
  exact (Checked.strict strict (.convert ta result.symm) (.convert tb result.symm)).cast result

-- The recorded binder may discard a written lambda annotation. Apply the
-- contextually typed function to the fresh variable, then contract that redex.
private theorem opened_typing
    (side : UnderBinder) (f : Typed u Γ t (.pi A B)) : Typed u (.ext Γ A) (side.term t) B := by
  have fresh : Typed u (.ext Γ A) (FunctionEta.freshApp t) B := by
    rw [← FunctionEta.cancel_fresh B]
    exact .app (f.weaken A) (.var 0)
  cases side with
  | applyFresh => exact fresh
  | body =>
    cases t with
    | var | univ | pi | app => exact fresh
    | lam D body =>
      have step : Preservation.WhStep (FunctionEta.freshApp (.lam D body))
        (plug (.var 0) (ren (upR Fin.succ) body)) := .beta
      simpa only [UnderBinder.term,FunctionEta.bodyAt,FunctionEta.cancel_fresh] using
        reduce_step step fresh

private theorem binder (formed : Declarative.Formed u Γ)
    (l r : UnderBinder) (e : Head.run fuel T [] = some (.pi A B,left)) (st : Declarative.Sorted u Γ T)
    (child : Declarative.Formed u (.ext Γ A) → Compare u (.ext Γ A) (l.term a) (r.term b) B) : Compare u Γ a b T := by
  intro aT bT
  obtain ⟨k,i,tSort⟩ := st
  have piSort := Declarative.head_preserves formed tSort e
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := Declarative.pi_parts piSort
  have p : Change Γ T (.pi A B) := .core (.beta (ParamAgreement.run_compatible e))
  have aPi := Typed.convert aT p
  have bPi := Typed.convert bT p
  have ext := Declarative.Formed.ext formed dom
  have leftBody := opened_typing l aPi
  have rightBody := opened_typing r bPi
  have inside := child ext leftBody rightBody
  have expand (side : UnderBinder) {v} (fn : Typed u Γ v (.pi A B)) (body : Typed u (.ext Γ A) (side.term v) B) :
      Checked u Γ v (.lam A (side.term v)) (.pi A B) := by
    refine ⟨fn,.lam (.of_ordinary dom) (.of_ordinary cod) body,fun ρ {σ τ} env => ?_⟩
    have eta := etaPair (fn.interpret ρ env)
    exact eta.rewrite (.beta .refl) ((Declarative.Equal.beta (.lam .refl (side.beta v))).subst τ)
  exact ((expand l aPi leftBody).trans ((Checked.lambda (.of_ordinary dom) (.of_ordinary cod) inside).trans
    (expand r bPi rightBody).symm)).cast p.symm

private theorem interpret (tr : Trace u Γ a b T) (formed : Declarative.Formed u Γ)
    (framed : tr.framedArguments = true) : Arguments tr ∧ (Start tr → Compare u Γ a b T) := by
  induction tr with
  | strict s => exact ⟨trivial,fun _ a b => .strict (Typed.of_ordinary s) a b⟩
  | identical e => cases e; exact ⟨trivial,fun _ a b => .coreEq a b (.beta .refl)⟩
  | «variable» e => cases e; exact ⟨trivial,fun _ a b => .coreEq a b (.beta .refl)⟩
  | heads lh rh c ih =>
    obtain ⟨args,inside⟩ := ih formed framed
    refine ⟨args,fun _ a b => ?_⟩
    have x := reduce_head lh a
    have y := reduce_head rh b
    exact .trans (.coreEq a x (.beta (ParamAgreement.run_compatible lh)))
      (.trans (inside (after_heads c lh rh) x y) (.coreEq y b (.beta (ParamAgreement.run_compatible rh).symm)))
  | bothLambda e st c ih | etaLeft e st c ih | etaRight e st c ih =>
    obtain ⟨openArg,framedBody⟩ : c.startsWithApplication = false ∧ c.framedArguments = true := by
      simpa only [Trace.framedArguments,Bool.and_eq_true,Bool.not_eq_true'] using framed
    have child := fun w => (ih w framedBody).2 (call_start c openArg)
    first
    | exact ⟨trivial,fun _ => binder formed .body .body e st child⟩
    | exact ⟨trivial,fun _ => binder formed .body .applyFresh e st child⟩
    | exact ⟨trivial,fun _ a b => .symm (binder formed .body .applyFresh e st child b a)⟩
  | @application _ Γ f F fuel left A B x y g T fn e arg fns ihArg ihFn =>
    obtain ⟨noApp,af,ff⟩ : arg.startsWithApplication = false ∧ arg.framedArguments = true ∧ fns.framedArguments = true := by
      simpa only [Trace.framedArguments,Bool.and_eq_true,Bool.not_eq_true'] using framed
    have args : Compare u Γ x y A := (ihArg formed af).2 (call_start arg noApp)
    have earlier := (ihFn formed ff).1
    refine ⟨⟨args,earlier⟩,fun h a b => ?_⟩
    obtain ⟨ha,hb⟩ := h
    cases ha with | app fi =>
     cases hb with | app gi =>
      have nf := fi.at_pi formed (Declarative.at_exposed_type formed fn e)
      have route := route_with_inert_right fns nf gi
      cases stop : stopsStrict fns with
      | true =>
        rw [stop] at route
        obtain ⟨_,strict⟩ := route.strict_result formed fn
        exact strict_app formed nf fn strict e a b
      | false =>
        rw [stop] at route
        obtain ⟨_,_,gPi,_,_⟩ := application_origin b
        have fs := prefix_sound formed fns nf gi stop fn gPi earlier
        exact application formed nf (route.right_neutral nf) fn e fs args a b

theorem run_checked (formed : Declarative.Formed u Γ) (ta : Typed u Γ a T) (tb : Typed u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) : Checked u Γ a b T := by
  obtain ⟨framed,entry⟩ := run_framed_arguments formed ok
  exact (interpret (run_trace formed ok) formed framed).2 (call_start _ entry) ta tb

-- Comparing two types in a shared universe makes them interchangeable for
-- any witness interpreted in this context, including under its assumptions.
theorem change_at_sort (formed : Declarative.Formed u Γ)
    (actual : Typed u Γ A (.univ k l)) (target : Typed u Γ B (.univ k l))
    (ok : run u steps inferDepth depth Γ A B (.univ k l) fuel = some (true,left)) :
    Change Γ A B := by
  intro ρ σ τ env
  obtain ⟨r,code⟩ := at_universe.mp ((run_checked formed actual target ok).value ρ env.left)
  exact .inr ⟨_,_,r,code⟩

-- The comparator can use arbitrary nested application, eta, strict equality
-- and reductions. Its successful result holds in every paired interpretation.
theorem run_sound (formed : Declarative.Formed u Γ) (ta : HasD u Γ a T) (tb : HasD u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) (env : Envs ρ Γ σ τ) :
    Omega.Consistency.At ρ (sub σ T) (sub τ T) (sub σ a) (sub τ b) :=
  (run_checked formed (.of_contextual ta) (.of_contextual tb) ok).value ρ env

#print axioms run_checked
#print axioms run_sound
end Omega.Consistency.SemanticComparison
