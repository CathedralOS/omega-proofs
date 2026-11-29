import ContextualReduction
import NeutralOrigin
import FunctionBodies

namespace Omega.FormationTyping.ContextualTrace
open Omega.Dependent Omega.IndexTyping RecursiveDecision NeutralOrigin DependentPiInversion
open ContextualReduction (Path ProductInversion)

-- A variable has its declared type. Following applications from that variable
-- compares two typings one Pi at a time, including each dependent result.
private theorem neutral_unique (inv : ProductInversion u) (formed : DependentRules.Formed u Γ) (n : Neutral t)
    (left : HasD u Γ t L) (right : HasD u Γ t R) : Path u Γ L R := by
  induction n generalizing L R with
  | var i => exact .trans (ContextualReduction.variable_origin formed left).symm (ContextualReduction.variable_origin formed right)
  | app nf ih =>
    obtain ⟨A,B,f,x,l⟩ := ContextualReduction.application_origin formed left
    obtain ⟨D,C,g,_,r⟩ := ContextualReduction.application_origin formed right
    have cod := (inv formed (ih f g)).2
    exact .trans l.symm (.trans (cod.reindex (singleEnv x)) r)

private theorem left_parts (inv : ProductInversion u) (formed : DependentRules.Formed u Γ) (n : Neutral f)
    (typed : HasD u Γ (.app f x) T) (fn : HasD u Γ f (.pi A B)) :
    HasD u Γ x A ∧ Path u Γ (plug x B) T := by
  obtain ⟨D,C,g,y,target⟩ := ContextualReduction.application_origin formed typed
  obtain ⟨dom,cod⟩ := inv formed (neutral_unique inv formed n g fn)
  exact ⟨dom.cast y,.trans (cod.reindex (singleEnv y)).symm target⟩

private def At (u : Nat) (Γ : Ctx n) (a b T : Tm n) := HasD u Γ a T → HasD u Γ b T → EqD u Γ a b T
-- A function prefix may only have its native type on the right. Keep the
-- induction result for each recorded argument until its domain is recovered.
private def Arguments : Trace u Γ a b T → Prop
  | .heads _ _ child => Arguments child
  | @Trace.application _ _ Γ _ _ _ _ A _ x y _ _ _ _ _ fn => At u Γ x y A ∧ Arguments fn
  | _ => True

private theorem application (inv : ProductInversion u) (formed : Declarative.Formed u Γ)
    (nf : Neutral f) (ng : Neutral g) (fn : Declarative.Derives u Γ f F)
    (e : Head.run fuel F [] = some (.pi A B,left)) (eqFn : EqD u Γ f g F) (args : At u Γ x y A)
    (ta : HasD u Γ (.app f x) T) (rb : HasD u Γ (.app g y) V) : EqD u Γ (.app f x) (.app g y) T := by
  let ctx := DependentRules.Formed.of_ordinary formed
  have fPi := Declarative.at_exposed_type formed fn e
  obtain ⟨_,_,piSort⟩ := Declarative.regularity formed fPi
  have fs := DependentRules.Derivation.atType eqFn (.beta (ParamAgreement.run_compatible e)) (DependentRules.of_typing piSort)
  obtain ⟨xA,target⟩ := left_parts inv ctx nf ta (DependentRules.of_typing fPi)
  obtain ⟨D,C,g,yD,_⟩ := ContextualReduction.application_origin ctx rb
  obtain ⟨dom,cod⟩ := inv ctx (neutral_unique inv ctx ng (DependentRules.typed_sides fs).2 g)
  have yA := dom.symm.cast yD
  have xy := args xA yA
  obtain ⟨⟨_,_,domain⟩,⟨_,_,body⟩⟩ := Declarative.pi_parts piSort
  have shift := index_image (DependentRules.of_typing domain) (DependentRules.of_typing body)
    ((body.scope (Declarative.Formed.ext formed domain).scope).2) xy
  have result : Path u Γ (plug x B) (plug y C) := .trans (.atSort shift) (cod.reindex (singleEnv yA))
  exact target.equality (.appEq fs xy (.app (DependentRules.typed_sides fs).1 xA) (result.symm.cast (.app g yD)))

private theorem prefix_sound (inv : ProductInversion u) (formed : Declarative.Formed u Γ) (tr : Trace u Γ a b T)
    (na : Neutral a) (ib : Inert b) (stop : stopsStrict tr = false) (typed : Declarative.Derives u Γ a T)
    (other : HasD u Γ b V) (args : Arguments tr) : EqD u Γ a b T := by
  induction tr with
  | strict => contradiction
  | identical e => cases e; exact .coreEq (DependentRules.of_typing typed) (DependentRules.of_typing typed) (.beta .refl)
  | «variable» e => cases e; exact .coreEq (DependentRules.of_typing typed) (DependentRules.of_typing typed) (.beta .refl)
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
      obtain ⟨_,_,g,_,_⟩ := ContextualReduction.application_origin (.of_ordinary formed) other
      exact application inv formed nf (p.right_neutral nf) fn e (ih formed nf ng stop fn g args.2) args.1
        (DependentRules.of_typing typed) other

-- Strictness at an inner function prefix determines the result sort even
-- if only contextual typing is available for the last argument.
private theorem strict_app (inv : ProductInversion u) (formed : Declarative.Formed u Γ) (nf : Neutral f)
    (fn : Declarative.Derives u Γ f F) (s : Declarative.Derives u Γ F (.univ .strict l))
    (e : Head.run fuel F [] = some (.pi A B,left)) (ta : HasD u Γ (.app f x) T) (tb : HasD u Γ (.app g y) T) :
    EqD u Γ (.app f x) (.app g y) T := by
  have sorted := Declarative.head_preserves formed s e
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := Declarative.pi_parts sorted
  have kind := (PiEquality.univ_injective (Declarative.type_unique (.pi dom cod) sorted)).1
  cases kind
  obtain ⟨xA,result⟩ := left_parts inv (.of_ordinary formed) nf ta (DependentRules.of_typing (Declarative.at_exposed_type formed fn e))
  have strict := DependentRules.instantiate (DependentRules.of_typing cod) xA
  exact result.equality (.strict strict (result.symm.cast ta) (result.symm.cast tb))

-- The recorded binder may discard a written lambda annotation. Apply the
-- contextually typed function to the fresh variable, then contract that redex.
private theorem opened_typing (inv : ProductInversion u) (formed : DependentRules.Formed u (.ext Γ A))
    (side : UnderBinder) (f : HasD u Γ t (.pi A B)) : HasD u (.ext Γ A) (side.term t) B := by
  have fresh : HasD u (.ext Γ A) (FunctionEta.freshApp t) B := by
    rw [← FunctionEta.cancel_fresh B]
    exact .app (DependentRules.weaken f A) (.var 0)
  cases side with
  | applyFresh => exact fresh
  | body =>
    cases t with
    | var | univ | pi | app => exact fresh
    | lam D body =>
      have step : Preservation.WhStep (FunctionEta.freshApp (.lam D body))
        (plug (.var 0) (ren (upR Fin.succ) body)) := .beta
      simpa only [UnderBinder.term,FunctionEta.bodyAt,FunctionEta.cancel_fresh] using
        ContextualReduction.reduce_step inv formed step fresh

private theorem binder (inv : ProductInversion u) (formed : Declarative.Formed u Γ)
    (l r : UnderBinder) (e : Head.run fuel T [] = some (.pi A B,left)) (st : Declarative.Sorted u Γ T)
    (child : Declarative.Formed u (.ext Γ A) → At u (.ext Γ A) (l.term a) (r.term b) B) : At u Γ a b T := by
  intro aT bT
  obtain ⟨k,i,tSort⟩ := st
  have piSort := Declarative.head_preserves formed tSort e
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := Declarative.pi_parts piSort
  have p : Path u Γ T (.pi A B) := .core (.beta (ParamAgreement.run_compatible e))
    ⟨k,i,DependentRules.of_typing tSort⟩ ⟨k,i,DependentRules.of_typing piSort⟩
  have aPi := p.cast aT
  have bPi := p.cast bT
  have ext := Declarative.Formed.ext formed dom
  have leftBody := opened_typing inv (.of_ordinary ext) l aPi
  have rightBody := opened_typing inv (.of_ordinary ext) r bPi
  have inside := child ext leftBody rightBody
  have expand (s : UnderBinder) {v} (fn : HasD u Γ v (.pi A B)) (body : HasD u (.ext Γ A) (s.term v) B) :
      EqD u Γ v (.lam A (s.term v)) (.pi A B) := by
    have eta := DependentRules.eta_expansion fn (DependentRules.of_typing dom) (DependentRules.of_typing cod)
    exact .trans eta (.coreEq (DependentRules.typed_sides eta).2
      (.lam (DependentRules.of_typing dom) (DependentRules.of_typing cod) body) (.beta (.lam .refl (s.beta v))))
  exact p.symm.equality (.trans (expand l aPi leftBody)
    (.trans (.lambdaEq (DependentRules.of_typing dom) (DependentRules.of_typing cod) inside) (.symm (expand r bPi rightBody))))

private def Start : Trace u Γ a b T → Prop
  | .application .. => Inert a ∧ Inert b
  | _ => True

private theorem call_start (tr : Trace u Γ a b T) (h : tr.startsWithApplication = false) : Start tr := by
  cases tr <;> first | trivial | contradiction

private theorem after_heads (tr : Trace u Γ h j T) (lh : Head.run fl a [] = some (h,mid))
    (rh : Head.run mid b [] = some (j,last)) : Start tr := by
  cases tr with
  | application => exact ⟨normalized_inert lh,normalized_inert rh⟩
  | strict | identical | «variable» | heads | bothLambda | etaLeft | etaRight => trivial

private theorem interpret (inv : ProductInversion u) (tr : Trace u Γ a b T) (formed : Declarative.Formed u Γ)
    (framed : tr.framedArguments = true) : Arguments tr ∧ (Start tr → At u Γ a b T) := by
  induction tr with
  | strict s => exact ⟨trivial,fun _ a b => .strict (DependentRules.of_typing s) a b⟩
  | identical e => cases e; exact ⟨trivial,fun _ a b => .coreEq a b (.beta .refl)⟩
  | «variable» e => cases e; exact ⟨trivial,fun _ a b => .coreEq a b (.beta .refl)⟩
  | heads lh rh c ih =>
    obtain ⟨args,inside⟩ := ih formed framed
    refine ⟨args,fun _ a b => ?_⟩
    have x := ContextualReduction.reduce_head inv (.of_ordinary formed) lh a
    have y := ContextualReduction.reduce_head inv (.of_ordinary formed) rh b
    exact .trans (.coreEq a x (.beta (ParamAgreement.run_compatible lh)))
      (.trans (inside (after_heads c lh rh) x y) (.coreEq y b (.beta (ParamAgreement.run_compatible rh).symm)))
  | bothLambda e st c ih | etaLeft e st c ih | etaRight e st c ih =>
    obtain ⟨openArg,framedBody⟩ : c.startsWithApplication = false ∧ c.framedArguments = true := by
      simpa only [Trace.framedArguments,Bool.and_eq_true,Bool.not_eq_true'] using framed
    have child := fun w => (ih w framedBody).2 (call_start c openArg)
    first
    | exact ⟨trivial,fun _ => binder inv formed .body .body e st child⟩
    | exact ⟨trivial,fun _ => binder inv formed .body .applyFresh e st child⟩
    | exact ⟨trivial,fun _ a b => .symm (binder inv formed .body .applyFresh e st child b a)⟩
  | @application _ Γ f F fuel left A B x y g T fn e arg fns ihArg ihFn =>
    obtain ⟨noApp,af,ff⟩ : arg.startsWithApplication = false ∧ arg.framedArguments = true ∧ fns.framedArguments = true := by
      simpa only [Trace.framedArguments,Bool.and_eq_true,Bool.not_eq_true'] using framed
    have args : At u Γ x y A := (ihArg formed af).2 (call_start arg noApp)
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
        exact strict_app inv formed nf fn strict e a b
      | false =>
        rw [stop] at route
        obtain ⟨_,_,gPi,_,_⟩ := ContextualReduction.application_origin (.of_ordinary formed) b
        have fs := prefix_sound inv formed fns nf gi stop fn gPi earlier
        exact application inv formed nf (route.right_neutral nf) fn e fs args a b

-- Both subjects need only the contextual judgment in the recorded context,
-- including when eta swaps them. The induction replays every actual child.
theorem run_sound_of_product_inversion (inv : ProductInversion u) (formed : Declarative.Formed u Γ)
    (ta : HasD u Γ a T) (tb : HasD u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) : EqD u Γ a b T := by
  obtain ⟨framed,entry⟩ := run_framed_arguments formed ok
  exact (interpret inv (run_trace formed ok) formed framed).2 (call_start _ entry) ta tb

#print axioms run_sound_of_product_inversion
end Omega.FormationTyping.ContextualTrace
