import NeutralOrigin
import ParallelPreservation
import RecursiveResidual

namespace Omega.FormationTyping.NeutralTransport
open Omega.Dependent Omega.IndexTyping Declarative Contextual RecursiveDecision NeutralOrigin DependentPiInversion

-- Each prefix has two independently formed native result types. Keep the
-- universe where they convert so the next pair of applications can use them.
structure Types (u : Nat) (Γ : Ctx n) (L R : Tm n) : Prop where
  paired : ∃ k l, Derives u Γ L (.univ k l) ∧ Derives u Γ R (.univ k l) ∧ EqD u Γ L R (.univ k l)

def Prefix (u : Nat) (Γ : Ctx n) (f g : Tm n) : Prop :=
  ∃ L R, Derives u Γ f L ∧ Derives u Γ g R ∧ Types u Γ L R ∧ EqD u Γ f g L

-- This inversion assertion has no checker, trace, term comparisons or fuel
-- in its premises. Both codomains are formed under their own native binder.
def ProductInversion (u : Nat) (Γ : Ctx n) : Prop :=
  ∀ {A R : Tm n} {B S : Tm (n+1)}, Types u Γ (.pi A B) (.pi R S) →
    (∃ kd i, EqD u Γ A R (.univ kd i)) ∧
    (∃ kc j, Derives u (.ext Γ A) B (.univ kc j) ∧ Derives u (.ext Γ R) S (.univ kc j) ∧
      EqD u (.ext Γ A) B S (.univ kc j))

-- Every comparison here is a proper argument child of the neutral spine.
-- Its right operand may have obtained a different native type.
def Argument (_tr : Trace u Γ x y A) : Prop :=
  ∀ {R k l}, Derives u Γ x A → Derives u Γ y R → EqD u Γ A R (.univ k l) → EqD u Γ x y A

def Arguments : Trace u Γ a b T → Prop
  | .heads _ _ child => Arguments child
  | .application _ _ arg fn => Argument arg ∧ Arguments fn
  | _ => True

private theorem same_universe (formed : Formed u Γ) (e : Equal L P) (sort : Derives u Γ L (.univ k l))
    (other : Sorted u Γ P) : Derives u Γ P (.univ k l) := by
  obtain ⟨_,_,p⟩ := other
  obtain ⟨_,_,s⟩ := regularity formed sort
  exact .convert p (ParallelPreservation.equal_agree e formed sort p).symm s

private theorem Types.replace (formed : Formed u Γ) (old : Types u Γ L R) (l : Equal L A) (r : Equal R B)
    (sa : Sorted u Γ A) (sb : Sorted u Γ B) : Types u Γ A B := by
  obtain ⟨k,i,sl,sr,rel⟩ := old.paired
  have a := same_universe formed l sl sa
  have b := same_universe formed r sr sb
  exact ⟨k,i,a,b,.trans (.coreEq (DependentRules.of_typing a) (DependentRules.of_typing sl) l.symm)
    (.trans rel (.coreEq (DependentRules.of_typing sr) (DependentRules.of_typing b) r))⟩

private theorem advance (formed : Formed u Γ) (invert : ProductInversion u Γ) (prev : Prefix u Γ f g)
    (fn : Derives u Γ f F) (e : Head.run fuel F [] = some (.pi A B,left))
    (la : Derives u Γ (.app f x) T) (ra : Derives u Γ (.app g y) V)
    (arg : Trace u Γ x y A) (interpret : Argument arg) : Prefix u Γ (.app f x) (.app g y) := by
  obtain ⟨K,H,fK,gH,types,functions⟩ := prev
  have fPi := at_exposed_type formed fn e
  obtain ⟨R,S,gPi,yR,_⟩ := application_origin ra
  have xA := (application_parts formed la fPi).1
  have l := type_unique fK fPi
  have r := type_unique gH gPi
  have pis := types.replace formed l r (regularity formed fPi) (regularity formed gPi)
  obtain ⟨⟨_,_,domains⟩,⟨k,i,b,s,cods⟩⟩ := invert pis
  have xy := interpret xA yR domains
  have ⟨_,_,sPi⟩ := regularity formed fPi
  have ⟨_,_,domain⟩ := (pi_parts sPi).1
  have rightAtLeft := DependentRules.under_converted_domain domains (DependentRules.typed_sides domains).2
    (DependentRules.of_typing s)
  have idx := index_image (DependentRules.of_typing domain) rightAtLeft
    ((b.scope (Formed.ext formed domain).scope).2) xy
  have atX := DependentRules.substitute cods (one x) Γ (singleEnv (DependentRules.of_typing xA))
  have result : EqD u Γ (plug x B) (plug y S) (.univ k i) := .trans atX idx
  have lx := Derives.app fPi xA
  have ry := Derives.app gPi yR
  have sl := applied_family b xA
  have sr := applied_family s yR
  have eqFn := DependentRules.Derivation.atType functions l (DependentRules.of_typing sPi)
  exact ⟨_,_,lx,ry,⟨k,i,sl,sr,result⟩,.appEq eqFn xy (DependentRules.of_typing lx)
    (.convert (DependentRules.of_typing ry) (.symm result) (DependentRules.of_typing sl))⟩

private theorem start (formed : Formed u Γ) (eq : f = g) (typed : Derives u Γ f F) : Prefix u Γ f g := by
  cases eq
  obtain ⟨k,l,s⟩ := regularity formed typed
  have refl {a A} (t : Derives u Γ a A) : EqD u Γ a a A := .coreEq (DependentRules.of_typing t)
    (DependentRules.of_typing t) (.beta .refl)
  exact ⟨_,_,typed,typed,⟨k,l,s,s,refl s⟩,refl typed⟩

theorem recover_prefix (tr : Trace u Γ a b T) (na : Neutral a) (nb : Neutral b)
    (ordinary : stopsStrict tr = false) (formed : Formed u Γ) (la : Derives u Γ a T) (ra : Typable u Γ b)
    (invert : ProductInversion u Γ) (children : Arguments tr) : Prefix u Γ a b := by
  induction tr with
  | strict => contradiction
  | identical e => exact start formed e la
  | «variable» e => exact start formed (congrArg Tm.var e) la
  | heads l r _ ih =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((neutral_stable na _).symm.trans l))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((neutral_stable nb _).symm.trans r))
    exact ih na nb ordinary formed la ra invert children
  | bothLambda | etaLeft => cases na
  | etaRight => cases nb
  | application fn e arg fns _ ih =>
    cases na with | app n =>
     cases nb with | app m =>
      obtain ⟨_,tb⟩ := ra
      have previous := ih n m ordinary formed fn (app_function_typable tb) invert children.2
      exact advance formed invert previous fn e la tb arg children.1

theorem run_neutral_sound (formed : Formed u Γ) (la : Derives u Γ a T) (rb : Derives u Γ b T)
    (na : Neutral a) (nb : Neutral b) (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (invert : ProductInversion u Γ) (children : Arguments (run_trace formed ok)) : EqD u Γ a b T := by
  let tr := run_trace formed ok
  cases stop : stopsStrict tr with
  | true =>
    have path := neutral_route tr na nb
    rw [stop] at path
    obtain ⟨_,strict⟩ := path.strict_result formed la
    exact .strict (DependentRules.of_typing strict) (DependentRules.of_typing la) (DependentRules.of_typing rb)
  | false =>
    obtain ⟨_,_,native,_,_,terms⟩ := recover_prefix tr na nb stop formed la ⟨_,rb⟩ invert children
    obtain ⟨_,_,s⟩ := regularity formed la
    exact .atType terms (type_unique native la) (DependentRules.of_typing s)

#print axioms recover_prefix
#print axioms run_neutral_sound

private def Start : Trace u Γ a b T → Prop
  | .application .. => Neutral a ∧ Neutral b
  | _ => True

private theorem start_of_call (tr : Trace u Γ a b T) (outer : tr.startsWithApplication = false) : Start tr := by
  cases tr <;> first | trivial | contradiction

-- A binder body may be typed under a different native context on the right.
-- The ordinary common-type case can use its existing composed proof.
def OpenBody {Γ : Ctx n} (ls rs : UnderBinder) (tr : Trace u Γ a b T) (A : Tm n) (B : Tm (n+1)) : Prop :=
  ∀ {R k l}, Derives u Γ a T → Derives u Γ b R → EqD u Γ T R (.univ k l) →
    (¬ Equal T R ∨ tr.composed = false) → EqD u (.ext Γ A) (ls.term a) (rs.term b) B

def BinderObligations : Trace u Γ a b T → Prop
  | .strict _ | .identical _ | .variable _ => True
  | .heads _ _ child => BinderObligations child
  | .application _ _ arg fn => BinderObligations arg ∧ BinderObligations fn
  | tr@(@Trace.bothLambda _ _ _ _ _ A B ..) => OpenBody .body .body tr A B
  | tr@(@Trace.etaLeft _ _ _ _ _ A B ..) => OpenBody .body .applyFresh tr A B
  | tr@(@Trace.etaRight _ _ _ _ _ A B ..) => OpenBody .applyFresh .body tr A B

private theorem recorded (tr : Trace u Γ a b T) (h : tr.recordedArgument = true) : Argument tr := by
  intro R k l a b eq
  exact recorded_argument_in_rules tr h (DependentRules.of_typing a)
    (.convert (DependentRules.of_typing b) (.symm eq) (DependentRules.typed_sides eq).1)

private theorem close_at_pi (l r : UnderBinder) (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : HasD u Γ b T)
    (e : Head.run fuel T [] = some (.pi A B,left)) (body : EqD u (.ext Γ A) (l.term a) (r.term b) B) :
    EqD u Γ a b T := by
  have f := at_exposed_type formed ta e
  obtain ⟨_,_,s⟩ := regularity formed f
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts s
  have fe := DependentRules.eta_expansion (DependentRules.of_typing f) (DependentRules.of_typing dom) (DependentRules.of_typing cod)
  have g := DependentRules.Derivation.coreConvert tb (.beta (ParamAgreement.run_compatible e)) (DependentRules.of_typing s)
  have ge := DependentRules.eta_expansion g (DependentRules.of_typing dom) (DependentRules.of_typing cod)
  have bridge (side : UnderBinder) {v} (exp : EqD u Γ v (.lam A (FunctionEta.freshApp v)) (.pi A B))
      (d : HasD u (.ext Γ A) (side.term v) B) : EqD u Γ v (.lam A (side.term v)) (.pi A B) :=
    .trans exp (.coreEq (DependentRules.typed_sides exp).2 (.lam (DependentRules.of_typing dom) (DependentRules.of_typing cod) d)
      (.beta (.lam .refl (side.beta v))))
  have eq := DependentRules.Derivation.trans (bridge l fe (DependentRules.typed_sides body).1)
    (.trans (.lambdaEq (DependentRules.of_typing dom) (DependentRules.of_typing cod) body)
      (.symm (bridge r ge (DependentRules.typed_sides body).2)))
  obtain ⟨_,_,target⟩ := regularity formed ta
  exact .atType eq (type_unique f ta) (DependentRules.of_typing target)

private theorem binder (l r : UnderBinder) (tr : Trace u Γ a b T) (formed : Formed u Γ)
    (e : Head.run fuel T [] = some (.pi A B,left)) (rule : OpenBody l r tr A B) : Argument tr := by
  intro R k level a b eq
  by_cases same : Equal T R
  · by_cases closed : tr.composed = true
    · obtain ⟨_,_,s⟩ := regularity formed a
      exact DependentRules.of_contextual (tr.composed_sound closed formed a (.convert b same.symm s))
    · exact close_at_pi l r formed a (.convert (DependentRules.of_typing b) (.symm eq) (DependentRules.typed_sides eq).1)
        e (rule a b eq (.inr (Bool.eq_false_iff.mpr closed)))
  · exact close_at_pi l r formed a (.convert (DependentRules.of_typing b) (.symm eq) (DependentRules.typed_sides eq).1)
      e (rule a b eq (.inl same))

private theorem exposed_start (tr : Trace u Γ h j T) (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b R)
    (lh : Head.run f₀ a [] = some (h,mid)) (rh : Head.run mid b [] = some (j,left)) : Start tr := by
  cases tr with
  | application => exact ⟨normalized_application formed ta lh,normalized_application formed tb rh⟩
  | strict | identical | «variable» | heads | bothLambda | etaLeft | etaRight => trivial

private theorem neutral_argument (tr : Trace u Γ a b T) (formed : Formed u Γ) (na : Neutral a) (nb : Neutral b)
    (invert : ProductInversion u Γ) (children : Arguments tr) : Argument tr := by
  intro R k l a b eq
  cases stop : stopsStrict tr with
  | true =>
    have path := neutral_route tr na nb
    rw [stop] at path
    obtain ⟨_,s⟩ := path.strict_result formed a
    exact .strict (DependentRules.of_typing s) (DependentRules.of_typing a)
      (.convert (DependentRules.of_typing b) (.symm eq) (DependentRules.typed_sides eq).1)
  | false =>
    obtain ⟨_,_,native,_,_,terms⟩ := recover_prefix tr na nb stop formed a ⟨_,b⟩ invert children
    obtain ⟨_,_,s⟩ := regularity formed a
    exact .atType terms (type_unique native a) (DependentRules.of_typing s)

private theorem arguments_from_binders (tr : Trace u Γ a b T) (formed : Formed u Γ) (invert : ProductInversion u Γ)
    (bounds : BinderObligations tr) (framed : tr.framedArguments = true) : Arguments tr ∧ (Start tr → Argument tr) := by
  induction tr with
  | strict s => exact ⟨trivial, fun _ => recorded (.strict s) rfl⟩
  | identical e => exact ⟨trivial,fun _ => recorded (.identical e) rfl⟩
  | «variable» e => exact ⟨trivial,fun _ => recorded (.variable e) rfl⟩
  | heads lh rh child ih =>
    obtain ⟨args,interpret⟩ := ih formed invert bounds framed
    refine ⟨args,fun _ {R k l} a b eq => ?_⟩
    have x := head_preserves formed a lh
    have y := head_preserves formed b rh
    have mid := interpret (exposed_start child formed a b lh rh) x y eq
    have left := DependentRules.Derivation.coreEq (DependentRules.of_typing a) (DependentRules.of_typing x)
      (.beta (ParamAgreement.run_compatible lh))
    have right := DependentRules.Derivation.coreEq (DependentRules.of_typing y) (DependentRules.of_typing b)
      (.beta (ParamAgreement.run_compatible rh).symm)
    exact .trans left (.trans mid (.transportEq right (.symm eq) (DependentRules.typed_sides eq).1))
  | @application _ Γ f F fuel left A B x y g T fn e arg fns ihArg ihFn =>
    obtain ⟨outer,af,ff⟩ : arg.startsWithApplication = false ∧ arg.framedArguments = true ∧ fns.framedArguments = true := by
      simpa only [Trace.framedArguments,Bool.and_eq_true,Bool.not_eq_true'] using framed
    have opened := start_of_call arg outer
    have ready : Argument arg := (ihArg formed invert bounds.1 af).2 opened
    have prev := (ihFn formed invert bounds.2 ff).1
    have children : Arguments (Trace.application (T := T) fn e arg fns) := ⟨ready,prev⟩
    exact ⟨children,fun h => neutral_argument _ formed h.1 h.2 invert children⟩
  | bothLambda e _ _ _ => exact ⟨trivial,fun _ => binder .body .body _ formed e bounds⟩
  | etaLeft e _ _ _ => exact ⟨trivial,fun _ => binder .body .applyFresh _ formed e bounds⟩
  | etaRight e _ _ _ => exact ⟨trivial,fun _ => binder .applyFresh .body _ formed e bounds⟩

theorem run_sound_from_products_and_bodies (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (invert : ProductInversion u Γ) (bounds : BinderObligations (run_trace formed ok)) : EqD u Γ a b T := by
  obtain ⟨framed,outer⟩ := run_framed_arguments formed ok
  have opened := start_of_call (run_trace formed ok) outer
  obtain ⟨k,l,s⟩ := regularity formed ta
  have ts := DependentRules.of_typing s
  have refl := DependentRules.Derivation.coreEq ts ts (.beta .refl)
  exact (arguments_from_binders (run_trace formed ok) formed invert bounds framed).2 opened ta tb refl

#print axioms run_sound_from_products_and_bodies

-- The common neutral head h is polymorphic in Z and returns Z → Z.
-- At L = F p and R = F q its two applications convert and have related
-- native Pis, but the right one cannot have the left Pi by ordinary typing.
theorem common_head_distinct_native_types :
    ∃ (Γ : Ctx 5) (f g L R : Tm 5), Formed 0 Γ ∧ Neutral f ∧ Neutral g ∧ origin f = origin g ∧
      Derives 0 Γ f (.pi L (wk L)) ∧ Derives 0 Γ g (.pi R (wk R)) ∧
      EqD 0 Γ f g (.pi L (wk L)) ∧ ¬ Derives 0 Γ g (.pi L (wk L)) := by
  let U {n} : Tm n := .univ .relevant (.lit 0)
  let H {n} : Tm n := .pi U (.pi (.var 0) (.var 1))
  obtain ⟨Γ,L,R,w,ld,rd,xy,apart⟩ := BinderTransport.distinct_domains
  let Δ := Ctx.ext Γ H
  have s : Derives 0 Γ H (.univ .relevant (.join (.next (.lit 0)) (.join (.lit 0) (.lit 0)))) :=
    .pi (.sort trivial) (.pi (.var 0) (.var 1))
  have lp := rename ld Fin.succ Δ (fun _ => rfl)
  have rp := rename rd Fin.succ Δ (fun _ => rfl)
  have h : Derives 0 Δ (.var 0) H := .var 0
  have x : Derives 0 Δ (.app (.var 0) (wk L)) (.pi (wk L) (wk (wk L))) := .app h lp
  have y : Derives 0 Δ (.app (.var 0) (wk R)) (.pi (wk R) (wk (wk R))) := .app h rp
  have indices := DependentRules.weaken_conversion (DependentRules.of_contextual xy) H
  have types := DependentPiInversion.index_image (Γ := Δ) (P := U) (A := .pi (.var 0) (.var 1))
    (DependentRules.Derivation.sort (k := .relevant) (l := .lit 0) trivial)
    (.pi (DependentRules.Derivation.var 0) (.var 1)) ⟨trivial,trivial⟩ indices
  have h' := DependentRules.of_typing h
  have eq := DependentRules.Derivation.appEq (.coreEq h' h' (.beta .refl)) indices
    (DependentRules.of_typing x) (.convert (DependentRules.of_typing y) (.symm types) (DependentRules.typed_sides types).1)
  refine ⟨Δ,.app (.var 0) (wk L),.app (.var 0) (wk R),wk L,wk R,.ext w s,
    .app (.var 0),.app (.var 0),rfl,x,y,eq,?_⟩
  intro wrong
  exact apart (BinderTransport.unweaken_equal (PiEquality.pi_injective (type_unique wrong y)).1)

#print axioms common_head_distinct_native_types
end Omega.FormationTyping.NeutralTransport
