import TraceAnalysis
import ContextApplication

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual NeutralConversion

-- Rust visits arguments before functions. The finished trace lets the proof
-- recover the functions' two native types before using the argument verdict.
private abbrev Arguments (u : Nat) (Γ : Ctx n) (a b : Tm n) :=
  (L R : Tm n) → Nat → Option { _left : Nat // ∀ {k l}, ArgEvidence u Γ a b L R k l }

private structure Replay (u : Nat) (Γ : Ctx n) (a b : Tm n) where
  cursor : (F : Tm n) → Derives u Γ a F → Nat → Option (Cursor u Γ a b)
  argument : Arguments u Γ a b
  bodyAt : (T : Tm n) → Nat → Option (PLift (Same u Γ a b T))

private def identicalReplay (e : a = b) : Replay u Γ a b := by
  subst b
  refine ⟨fun F typed budget => some ⟨_,Γ,Tm.var,Tm.var,F,budget,?_⟩,?_,fun _ _ => none⟩
  · intro ctx _ _
    simp only [sub_vars]
    exact ⟨ctx,Coherence.identity _,regularity ctx typed,typed,typed,.known (.core typed typed (.beta .refl))⟩
  · exact fun _ _ budget => some ⟨budget,fun {_ _} _ ta _ _ _ => .known (.core ta ta (.beta .refl))⟩

private theorem fromHeads (lh : Head.run fuel a [] = some (h,mid)) (rh : Head.run mid b [] = some (j,left))
    (formed : Formed u Γ) (ta : Derives u Γ a L) (tb : Derives u Γ b R)
    (sort : Derives u Γ L (.univ k l)) (types : Same u Γ L R (.univ k l)) (child : Same u Γ h j L) :
    Same u Γ a b L := by
  have lb := Judgment.known (u := u) (.core ta (head_preserves formed ta lh) (.beta (ParamAgreement.run_compatible lh)))
  have rb := Judgment.known (u := u) (.core (head_preserves formed tb rh) tb (.beta (ParamAgreement.run_compatible rh).symm))
  exact .trans lb (.trans child (.transportEq rb (.symm types) sort))

private def headCursor (lh : Head.run fuel a [] = some (h,mid)) (rh : Head.run mid b [] = some (j,left))
    (c : Cursor u Γ h j) : Cursor u Γ a b :=
  ⟨c.arity,c.telescope,c.lhs,c.rhs,c.family,c.fuel,by
    rintro ctx ⟨_,ta⟩ ⟨_,tb⟩
    have hl := head_preserves ctx ta lh
    have hr := head_preserves ctx tb rh
    obtain ⟨tel,env,⟨k,l,sort⟩,nh,nj,eq⟩ := c.sound ctx ⟨_,hl⟩ ⟨_,hr⟩
    have sl := Declarative.substitute sort _ Γ env.left
    have sr := Declarative.substitute sort _ Γ env.right
    have la := Derives.convert ta (type_unique hl nh) sl
    have rb := Derives.convert tb (type_unique hr nj) sr
    exact ⟨tel,env,⟨k,l,sort⟩,la,rb,fromHeads lh rh ctx la rb sl (env.terms sort) eq⟩⟩

-- Start at a shared variable or identical function. Each application
-- consumes one Pi in its original telescope, retaining the still-dependent
-- codomain. Arguments read only their recorded comparison constructors.
def Trace.spineTelescope {n} {Γ : Ctx n} {a b Q : Tm n} : Trace u Γ a b Q → Option Telescope
  | .identical _ | .variable _ => some ⟨n,Q⟩
  | .heads _ _ child => child.spineTelescope
  | .application _ _ args fns => do
    let ⟨m,.pi _ body⟩ ← fns.spineTelescope | none
    if args.recordedArgument then some ⟨m+1,body⟩ else none
  | _ => none

private theorem same_cursor {Γ : Ctx n} {a b : Tm n} (e : a = b) (typed : Derives u Γ a Q) :
    ∃ c : Cursor u Γ a b, cursorTelescope c = ⟨n,Q⟩ := by
  subst b
  refine ⟨⟨n,Γ,Tm.var,Tm.var,Q,0,?_⟩,rfl⟩
  intro formed _ _
  simp only [sub_vars]
  exact ⟨formed,Coherence.identity _,regularity formed typed,typed,typed,.known (.core typed typed (.beta .refl))⟩

private theorem Trace.spine_cursor (t : Trace u Γ a b Q) (formed : Formed u Γ)
    (typed : Derives u Γ a Q) (selected : t.spineTelescope = some tip) :
    ∃ c : Cursor u Γ a b, cursorTelescope c = tip := by
  induction t generalizing tip with
  | strict | bothLambda | etaLeft | etaRight => contradiction
  | identical e =>
    obtain rfl := Option.some.inj selected
    exact same_cursor e typed
  | «variable» e =>
    obtain rfl := Option.some.inj selected
    exact same_cursor (congrArg Tm.var e) typed
  | heads l r _ ih =>
    obtain ⟨c,tip⟩ := ih formed (head_preserves formed typed l) selected
    exact ⟨headCursor l r c,tip⟩
  | @application _ Γ f F fuel left A B x y g T fn expose args fns _ ih =>
    cases got : fns.spineTelescope with
    | none => simp [Trace.spineTelescope,got] at selected
    | some pair =>
      obtain ⟨m,family⟩ := pair
      cases family with
      | var | univ | app | lam => simp [Trace.spineTelescope,got] at selected
      | pi D E =>
        by_cases accepted : args.recordedArgument = true
        · obtain rfl : (⟨m+1,E⟩ : Telescope) = tip := by simpa [Trace.spineTelescope,got,accepted] using selected
          obtain ⟨c,old⟩ := ih formed fn got
          obtain ⟨next,_,h⟩ := recordedApplication_advances c fn expose args old accepted
          exact ⟨next,h⟩
        · simp [Trace.spineTelescope,got,accepted] at selected

theorem Trace.spine_sound (t : Trace u Γ a b Q) (formed : Formed u Γ)
    (ta : Derives u Γ a Q) (tb : Derives u Γ b Q) (selected : t.spineTelescope = some tip) :
    Same u Γ a b Q := by
  obtain ⟨c,_⟩ := t.spine_cursor formed ta selected
  obtain ⟨_,_,_,left,_,eq⟩ := c.sound formed ⟨_,ta⟩ ⟨_,tb⟩
  obtain ⟨_,_,sort⟩ := regularity formed ta
  exact .atType eq (type_unique left ta) sort

-- An earlier argument can supply the very function type that a later
-- application needs to expose. Once both intermediate results have a common
-- native type, keep its instantiated form in the ambient context.
private def specialize (steps : Nat) (c : Cursor u Γ a b) : Cursor u Γ a b :=
  let L := sub c.lhs c.family
  let R := sub c.rhs c.family
  match ConversionDecision.termEquality steps R L c.fuel with
  | none => c
  | some ⟨left,sameType⟩ => ⟨_,Γ,Tm.var,Tm.var,L,left,by
    intro ctx ta tb
    obtain ⟨_,_,_,native,other,eq⟩ := c.sound ctx ta tb
    obtain ⟨k,l,sorted⟩ := regularity ctx native
    simp only [sub_vars]
    exact ⟨ctx,Coherence.identity _,⟨k,l,sorted⟩,native,.convert other sameType sorted,eq⟩⟩

private abbrev At (u : Nat) (Γ : Ctx n) (a b T : Tm n) :=
  Nat → Option { _left : Nat // Derives u Γ a T → Derives u Γ b T → Same u Γ a b T }

-- A spine can occur inside an argument or under any number of eta steps.
-- The same recorded execution supplies the evidence for each nested spine.
def Trace.composed (t : Trace u Γ a b T) : Bool :=
  t.spineTelescope.isSome || match t with
  | .strict _ | .identical _ | .variable _ => true
  | .heads _ _ child | .etaLeft _ _ child | .etaRight _ _ child | .bothLambda _ _ child => child.composed
  | .application _ _ args fns => fns.terminal && args.composed

private theorem compose_binder (l r : UnderBinder) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) (expose : Head.run fuel T [] = some (.pi A B,left))
    (child : Formed u (.ext Γ A) → Derives u (.ext Γ A) (l.term a) B → Derives u (.ext Γ A) (r.term b) B →
      Same u (.ext Γ A) (l.term a) (r.term b) B) : Same u Γ a b T := by
  have f := at_exposed_type formed ta expose
  have g := at_exposed_type formed tb expose
  obtain ⟨_,_,sort⟩ := regularity formed f
  obtain ⟨_,_,dom⟩ := (pi_parts sort).1
  exact fromFunctionBodies l r formed ta tb expose (child (.ext formed dom) (l.typed formed f) (r.typed formed g))

theorem Trace.composed_sound (t : Trace u Γ a b T) (covered : t.composed = true) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) : Same u Γ a b T := by
  induction t with
  | strict s => exact .strict s (.base ta) (.base tb)
  | identical e => cases e; exact .known (.core ta tb (.beta .refl))
  | «variable» e => cases e; exact .known (.core ta tb (.beta .refl))
  | heads l r child ih =>
    have sub : child.composed = true := by
      obtain spine | sub := Bool.or_eq_true_iff.mp covered
      · rw [Trace.composed.eq_def]
        exact Bool.or_eq_true_iff.mpr (.inl spine)
      · exact sub
    have x := head_preserves formed ta l
    have y := head_preserves formed tb r
    exact .trans (.betaEq (.base ta) (.base x) (ParamAgreement.run_compatible l))
      (.trans (ih sub formed x y) (.betaEq (.base y) (.base tb) (ParamAgreement.run_compatible r).symm))
  | etaLeft e s child ih => exact compose_binder .body .applyFresh formed ta tb e (ih covered)
  | etaRight e s child ih => exact .symm (compose_binder .body .applyFresh formed tb ta e (ih covered))
  | bothLambda e s child ih => exact compose_binder .body .body formed ta tb e (ih covered)
  | application f e args fns ih _ =>
    obtain spine | kids := Bool.or_eq_true_iff.mp covered
    · exact (Trace.application f e args fns).spine_sound formed ta tb (Option.some_get spine).symm
    · obtain ⟨terminal,sub⟩ := Bool.and_eq_true_iff.mp kids
      exact terminal_application formed f e fns terminal ta tb (ih sub formed)

private theorem binderDomain (formed : Formed u Γ) (sort : Sorted u Γ T)
    (head : Head.run fuel T [] = some (.pi A B,left)) : Sorted u Γ A := by
  obtain ⟨_,_,s⟩ := sort
  exact (pi_parts (head_preserves formed s head)).1

private def atBinders (l r : UnderBinder) (formed : Formed u Γ) (target : Sorted u Γ T)
    (expose : Head.run fuel T [] = some (.pi A B,left))
    (child : Replay u (.ext Γ A) (l.term a) (r.term b)) : At u Γ a b T := fun budget => do
  let ⟨rest,body⟩ ← child.argument B B budget
  return ⟨rest,fun ta tb => by
    obtain ⟨_,_,dom⟩ := binderDomain formed target expose
    have ctx := Formed.ext formed dom
    have f := l.typed formed (at_exposed_type formed ta expose)
    have g := r.typed formed (at_exposed_type formed tb expose)
    obtain ⟨_,_,s⟩ := regularity ctx f
    exact fromFunctionBodies l r formed ta tb expose (body ctx f g s (.known (.core s s (.beta .refl))))⟩

-- The eta trace chose Q before opening either function. Reuse it whenever
-- both native types reduce to Q. A cursor additionally needs the right
-- function's native type, which the ordinary inference theorem supplies.
private def atReplay {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat) (a b Q : Tm n)
    (sorted : Sorted u Γ Q) (same : At u Γ a b Q) : Replay u Γ a b :=
  ⟨fun F ta budget => do
    match inf : Ordinary.engine u (ConversionDecision.decision steps) depth Γ b budget with
    | none => none
    | some (G,afterInfer) =>
      let ⟨r₁,l⟩ ← ConversionDecision.termEquality steps F Q afterInfer
      let ⟨r₂,r⟩ ← ConversionDecision.termEquality steps G Q r₁
      let ⟨rest,rule⟩ ← same r₂
      return ⟨_,Γ,Tm.var,Tm.var,Q,rest,by
        intro ctx _ _
        obtain ⟨k,i,s⟩ := sorted
        have x := Derives.convert ta l s
        have y := Derives.convert (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed inf).1 r s
        simp only [sub_vars]
        exact ⟨ctx,Coherence.identity _,⟨k,i,s⟩,x,y,rule x y⟩⟩,
   fun L R budget => do
     let ⟨r₁,l⟩ ← ConversionDecision.termEquality steps L Q budget
     let ⟨r₂,r⟩ ← ConversionDecision.termEquality steps R Q r₁
     let ⟨rest,rule⟩ ← same r₂
     return ⟨rest,fun {_ _} _ ta tb dest _ => by
       obtain ⟨_,_,s⟩ := sorted
       exact .atType (rule (.convert ta l s) (.convert tb r s)) l.symm dest⟩,
   fun _ _ => none⟩

private abbrev AtNative (u : Nat) (Γ : Ctx n) (a b : Tm n) :=
  Nat → Option { _left : Nat // ∀ {X Y}, Derives u Γ a X → Derives u Γ b Y →
    Same u Γ a b X ∧ Same u Γ b a Y }

-- The substitutions carried by a cursor also compare the types of its
-- results. This recovers both orientations at their respective native
-- types without requiring that the right body type-check at the left type.
private def nativeBodies {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat)
    {a b : Tm n} (child : Replay u Γ a b) : AtNative u Γ a b := fun budget => do
  match inf : Ordinary.engine u (ConversionDecision.decision steps) depth Γ a budget with
  | none => none
  | some (F,afterInfer) =>
    let c ← child.cursor F (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed inf).1 afterInfer
    return ⟨c.fuel,fun {_ _} ta tb => by
      obtain ⟨_,env,⟨_,_,sort⟩,la,rb,eq⟩ := c.sound formed ⟨_,ta⟩ ⟨_,tb⟩
      have rightSort := Declarative.substitute sort _ Γ env.right
      have rev := Judgment.transportEq (.symm eq) (env.terms sort) rightSort
      obtain ⟨_,_,sl⟩ := regularity formed ta
      obtain ⟨_,_,sr⟩ := regularity formed tb
      exact ⟨.atType eq (type_unique la ta) sl,.atType rev (type_unique rb tb) sr⟩⟩

private def exchange (pair : AtNative u Γ a b) : AtNative u Γ b a := fun fuel => do
  let ⟨rest,body⟩ ← pair fuel
  return ⟨rest,fun {_ _} tb ta => (body ta tb).symm⟩

-- Rust opens the recorded domain A. Reconstruct the two dependent
-- codomains under that binder from the original operand types.
private def nativeArguments (l r : UnderBinder) (steps : Nat) (A : Tm n) {Γ : Ctx n} {a b : Tm n}
    (domain : Sorted u Γ A) (body : AtNative u (.ext Γ A) (l.term a) (r.term b)) : Arguments u Γ a b := fun L R budget => do
  match lh : Head.run budget L [] with
  | some (.pi D B,r₁) =>
    match rh : Head.run r₁ R [] with
    | some (.pi E C,r₂) =>
      let ⟨r₃,ld⟩ ← ConversionDecision.termEquality steps D A r₂
      let ⟨r₄,rd⟩ ← ConversionDecision.termEquality steps E A r₃
      let ⟨last,eq⟩ ← body r₄
      return ⟨last,fun {_ _} ctx ta tb sort types => by
        have f := atAlignedDomain ctx ta lh ld domain
        have g := atAlignedDomain ctx tb rh rd domain
        exact fromNativeBodies l r ctx ta tb f g sort types (eq (l.typed ctx f) (r.typed ctx g)).1⟩
    | _ => none
  | _ => none

-- A recorded body comparison may type its arguments by a conversion that
-- ordinary inference cannot derive. Use that proof at the Pi selected by
-- the source. The enclosing arguments keep their independently checked types.
private def contextualArguments (l r : UnderBinder) (steps : Nat) (sorted : Sorted u Γ Q)
    (expose : Head.run fuel Q [] = some (.pi A B,remaining))
    (child : Nat → Option (PLift (Same u (.ext Γ A) (l.term a) (r.term b) B))) :
    Arguments u Γ a b := fun L _ budget => do
  let ⟨next,align⟩ ← ConversionDecision.termEquality steps L Q budget
  let ⟨eq⟩ ← child next
  return ⟨next,fun {_ _} formed ta tb sort types => by
    obtain ⟨_,_,s⟩ := sorted
    have piSort := head_preserves formed s expose
    have lh := at_exposed_type formed (Derives.convert ta align s) expose
    have right := Judgment.convert (.base tb) (.symm types) sort
    have exposed := Judgment.coreConvert (.coreConvert right align s)
      (.beta (ParamAgreement.run_compatible expose)) piSort
    have matched := fromContextualBodies l r ⟨_,_,piSort⟩ (.base lh) exposed eq
    exact .atType matched ((Equal.beta (ParamAgreement.run_compatible expose)).symm.trans align.symm) sort⟩

private def beforeHead {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat)
    (a h T : Tm n) (typed : Has u Γ h T) (budget : Nat) : Option (PLift (Has u Γ a T)) :=
  if e : SpineInference.sameTerm a h then
    some ⟨(SpineInference.term_equal a h |>.mp e) ▸ typed⟩
  else match ok : Certificate.checkType u steps depth depth Γ a T budget with
    | none => none
    | some _ => some ⟨.base (Certificate.check_sound u _ _ _ _ _ _ _ _ formed ok).1⟩

private def binderArguments (base : Replay u Γ a b) (native contextual : Arguments u Γ a b) : Replay u Γ a b :=
  { base with argument := fun L R fuel =>
      (base.argument L R fuel).orElse fun _ => (native L R fuel).orElse fun _ => contextual L R fuel }

private def replay (formed : Formed u Γ) (steps depth : Nat) (tr : Trace u Γ a b Q) : Replay u Γ a b :=
  match tr with
  | @Trace.strict _ _ _ Q level a b strict =>
    ⟨fun _ _ _ => none,fun L _ budget =>
      if same : SpineInference.sameTerm Q L then
        some ⟨budget,fun {_ _} _ ta tb sort types => by
          have eq := (SpineInference.term_equal _ _).mp same
          subst L
          exact .strict strict (.base ta) (.convert (.base tb) (.symm types) sort)⟩
      else none,fun _ _ => none⟩
  | .identical e => identicalReplay e
  | .variable e => identicalReplay (congrArg Tm.var e)
  | @Trace.heads _ _ _ a h _ b j _ _ _ lh rh child =>
    let sub := replay formed steps depth child
    ⟨fun F ta budget => (sub.cursor F (head_preserves formed ta lh) budget).map (headCursor lh rh),
      fun L R budget => do
        let ⟨left,childEq⟩ ← sub.argument L R budget
        return ⟨left,fun {_ _} ctx ta tb sort types => fromHeads lh rh ctx ta tb sort types
          (childEq ctx (head_preserves ctx ta lh) (head_preserves ctx tb rh) sort types)⟩,
      fun T budget => do
        let ⟨eq⟩ ← sub.bodyAt T budget
        let ⟨ta⟩ ← beforeHead formed steps depth a h T (same_typed eq).1 budget
        let ⟨tb⟩ ← beforeHead formed steps depth b j T (same_typed eq).2 budget
        return ⟨.trans (.betaEq ta (same_typed eq).1 (ParamAgreement.run_compatible lh))
          (.trans eq (.betaEq (same_typed eq).2 tb (ParamAgreement.run_compatible rh).symm))⟩⟩
  | @Trace.etaLeft _ _ _ _ _ _ _ _ v g D expose sorted body =>
    have domain := binderDomain formed sorted expose
    have ext := domain.elim fun _ ⟨_,s⟩ => Formed.ext formed s
    let child := replay ext steps depth body
    let base := atReplay formed steps depth (.lam D v) g _ sorted (atBinders .body .applyFresh formed sorted expose child)
    binderArguments base
      (nativeArguments .body .applyFresh steps _ domain (nativeBodies ext steps depth child))
      (contextualArguments .body .applyFresh steps sorted expose (fun budget => child.bodyAt _ budget))
  | @Trace.etaRight _ _ _ _ _ _ _ _ w f E expose sorted body =>
    have domain := binderDomain formed sorted expose
    have ext := domain.elim fun _ ⟨_,s⟩ => Formed.ext formed s
    let child := replay ext steps depth body
    let base := atReplay formed steps depth _ _ _ sorted fun budget => do
      let ⟨rest,rule⟩ ← atBinders (a := .lam E w) (b := f) .body .applyFresh formed sorted expose child budget
      return ⟨rest,fun ta tb => .symm (rule tb ta)⟩
    binderArguments base
      (nativeArguments .applyFresh .body steps _ domain (exchange (nativeBodies ext steps depth child)))
      (contextualArguments .applyFresh .body steps sorted expose (fun budget => (child.bodyAt _ budget).map (fun p => ⟨.symm p.down⟩)))
  | @Trace.bothLambda _ _ _ _ _ _ _ _ v w D E expose sorted body =>
    have domain := binderDomain formed sorted expose
    have ext := domain.elim fun _ ⟨_,s⟩ => Formed.ext formed s
    let child := replay ext steps depth body
    let base := atReplay formed steps depth (.lam D v) (.lam E w) _ sorted (atBinders .body .body formed sorted expose child)
    binderArguments base
      (nativeArguments .body .body steps _ domain (nativeBodies ext steps depth child))
      (contextualArguments .body .body steps sorted expose (fun budget => child.bodyAt _ budget))
  | @Trace.application _ _ _ f F _ _ _ _ x y g _ fn expose args fns =>
    let functions := replay formed steps depth fns
    let arguments := replay formed steps depth args
    let result := fun budget => do
      let c ← functions.cursor F fn budget
      if let some next := recordedApplication c fn expose args then
        return specialize steps next
      let next ← advanceWith u steps depth Γ f g x y c (fun L R _ _ budget =>
        (arguments.argument L R budget).map fun ev => ⟨ev.val,ev.property⟩)
      return specialize steps next
    ⟨fun _ _ => result,fun _ _ budget => do
      let c ← result budget
      return ⟨c.fuel,fun {_ _} ctx ta tb sort _ => by
        obtain ⟨_,_,_,native,_,eq⟩ := c.sound ctx ⟨_,ta⟩ ⟨_,tb⟩
        exact .atType eq (type_unique native ta) sort⟩,
     fun T budget => do
       let c ← functions.cursor F fn budget
       contextualApplication formed steps depth f g x y T c args⟩

-- The additional budget bounds reconstruction of the telescope. It does
-- not change a single verdict or the remaining fuel of the recorded run.
def replayApplications (formed : Formed u Γ) (steps depth budget : Nat) (tr : Trace u Γ a b T)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) : Option (PLift (Same u Γ a b T)) := do
  let ⟨_,rule⟩ ← (replay formed steps depth tr).argument T T budget
  return ⟨by
    obtain ⟨_,_,sort⟩ := regularity formed ta
    exact rule formed ta tb sort (.known (.core sort sort (.beta .refl)))⟩

#print axioms replayApplications
#print axioms Trace.spine_sound
#print axioms Trace.composed_sound
end Omega.FormationTyping.RecursiveDecision
