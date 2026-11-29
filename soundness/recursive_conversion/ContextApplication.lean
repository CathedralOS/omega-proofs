import NeutralConversion
import RecursiveDecision
import ContextSubstitution
import FunctionBodies

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual NeutralConversion

private def typable {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat) (f : Tm n) (fuel : Nat) :
    Option { _rest : Nat // Typable u Γ f } := do
  match eq : Ordinary.engine u (ConversionDecision.decision steps) depth Γ f fuel with
  | some (F,rest) => return ⟨rest, ⟨F,(ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed eq).1⟩⟩
  | none => none

private def sorted {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat) (T : Tm n) (fuel : Nat) :
    Option { _rest : Nat // Sorted u Γ T } := do
  match eq : asSort (Ordinary.engine u (ConversionDecision.decision steps) depth Γ T fuel) with
  | some (k,l,rest) => return ⟨rest, k,l,(sort_correct (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed) eq).1⟩
  | none => none

-- The operand may only have ordinary typing at its right-hand domain.
-- In that case the telescope's equality transports it to the left domain.
private def atDomain {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat) (t L R : Tm n) (fuel : Nat) :
    Option { _rest : Nat // ∀ {k l}, Derives u Γ L (.univ k l) →
      Same u Γ L R (.univ k l) → Has u Γ t L } := do
  match left : Certificate.checkType u steps depth depth Γ t L fuel with
  | some rest => return ⟨rest,fun _ _ => .base (Certificate.check_sound u _ _ _ _ _ _ _ _ formed left).1⟩
  | none =>
    match right : Certificate.checkType u steps depth depth Γ t R fuel with
    | some rest => return ⟨rest,fun s eq => .convert (.base (Certificate.check_sound u _ _ _ _ _ _ _ _ formed right).1) (.symm eq) s⟩
    | none => none

private def traceBeta (tr : Trace u Γ x y Q) : Option (PLift (ParamAgreement.Beta x y)) :=
  match tr with
  | .identical e => some ⟨e ▸ .refl⟩
  | .variable e => some ⟨e ▸ .refl⟩
  | .heads l r t => (traceBeta t).map fun ⟨inside⟩ =>
    ⟨(ParamAgreement.run_compatible l).trans (inside.trans (ParamAgreement.run_compatible r).symm)⟩
  | .application _ _ args fns => do
    let ⟨a⟩ ← traceBeta args
    let ⟨f⟩ ← traceBeta fns
    return ⟨.app f a⟩
  | _ => none

-- Rust inferred the left function before comparing the arguments. Its
-- normalized Pi and the telescope's instantiated Pi describe the same
-- function, so their domains agree even when they differ in syntax.
private def recordedArgument (tr : Trace u Γ x y Q) : Option (PLift
    (∀ {L R k l}, Equal L Q → Derives u Γ L (.univ k l) → Same u Γ L R (.univ k l) →
      Derives u Γ x L → Derives u Γ y R → Same u Γ x y L)) :=
  match tr with
  | .strict sorted => some ⟨fun align dom sides x y =>
    .atType (.strict sorted (.base (.convert x align sorted))
      (.coreConvert (.convert (.base y) (.symm sides) dom) align sorted)) align.symm dom⟩
  | other => (traceBeta other).map fun ⟨eq⟩ => ⟨fun _ dom sides x y =>
    .betaEq (.base x) (.convert (.base y) (.symm sides) dom) eq⟩

-- Recognize the portion of the original trace for which argument equality
-- survives transport to its native domain. The check reads constructors only.
private def Trace.betaArgument : Trace u Γ x y Q → Bool
  | .identical _ | .variable _ => true
  | .heads _ _ child => child.betaArgument
  | .application _ _ args fns => args.betaArgument && fns.betaArgument
  | _ => false

def Trace.recordedArgument : Trace u Γ x y Q → Bool
  | .strict _ => true
  | other => other.betaArgument

private theorem betaArgument_present (t : Trace u Γ x y Q) (h : t.betaArgument = true) :
    (traceBeta t).isSome := by
  induction t with
  | strict | etaLeft | etaRight | bothLambda => contradiction
  | identical | «variable» => rfl
  | heads _ _ _ ih => simpa [traceBeta] using ih h
  | application _ _ args fns a f =>
    obtain ⟨ha,hf⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨va,ea⟩ := Option.isSome_iff_exists.mp (a ha)
    obtain ⟨vf,ef⟩ := Option.isSome_iff_exists.mp (f hf)
    simp [traceBeta,ea,ef]

private theorem recordedArgument_present (t : Trace u Γ x y Q) (h : t.recordedArgument = true) :
    (recordedArgument t).isSome := by
  cases t with
  | strict => rfl
  | identical | «variable» => rfl
  | heads | application => simpa [recordedArgument] using betaArgument_present _ h
  | etaLeft | etaRight | bothLambda => contradiction

theorem recorded_argument_in_rules (tr : Trace u Γ x y Q) (h : tr.recordedArgument = true)
    (a : DependentRules.Derivation u Γ (.typing x Q)) (b : DependentRules.Derivation u Γ (.typing y Q)) :
    DependentRules.Derivation u Γ (.conversion x y Q) := by
  cases tr with
  | strict s => exact .strict (DependentRules.of_typing s) a b
  | identical e => exact .coreEq a b (e ▸ .beta .refl)
  | «variable» e => cases e; exact .coreEq a b (.beta .refl)
  | heads l r child =>
    have e := ((traceBeta child).get (betaArgument_present child h)).down
    exact .coreEq a b (.beta ((ParamAgreement.run_compatible l).trans (e.trans (ParamAgreement.run_compatible r).symm)))
  | application fn expose args fns =>
    let tree := Trace.application (T := Q) fn expose args fns
    exact .coreEq a b (.beta (((traceBeta tree).get (betaArgument_present tree h)).down))
  | etaLeft | etaRight | bothLambda => contradiction

-- Each native function checks under its own binder. The domain and
-- codomain equalities transport the entire right body before using its
-- recorded comparison in the context actually selected by the checker.
theorem transported_bodies (l r : UnderBinder) (formed : Formed u Γ)
    (f : Derives u Γ a (.pi A B)) (g : Derives u Γ b (.pi E C))
    (domains : DependentRules.Derivation u Γ (.conversion A E (.univ kd i)))
    (codomains : DependentRules.Derivation u (.ext Γ A) (.conversion B C (.univ kc j)))
    (functions : DependentRules.Derivation u Γ (.conversion (.pi A B) (.pi E C) (.univ k t)))
    (body : DependentRules.Derivation u (.ext Γ A) (.typing (l.term a) B) →
      DependentRules.Derivation u (.ext Γ A) (.typing (r.term b) B) →
      DependentRules.Derivation u (.ext Γ A) (.conversion (l.term a) (r.term b) B)) :
    DependentRules.Derivation u Γ (.conversion a b (.pi A B)) := by
  have ⟨dom,otherDom⟩ := DependentRules.typed_sides domains
  have cod := (DependentRules.typed_sides codomains).1
  have lhs := DependentRules.of_typing (l.typed formed f)
  have rhs := DependentRules.under_converted_domain domains otherDom (DependentRules.of_typing (r.typed formed g))
  have bodies := body lhs (.convert rhs (.symm codomains) cod)
  have aEta := DependentRules.eta_expansion (DependentRules.of_typing f) dom cod
  have bEta := DependentRules.eta_expansion (.convert (DependentRules.of_typing g) (.symm functions)
    (DependentRules.typed_sides functions).1) dom cod
  have ⟨left,right⟩ := DependentRules.typed_sides bodies
  have leftBeta := DependentRules.Derivation.coreEq (DependentRules.typed_sides aEta).2
    (.lam dom cod left) (.beta (.lam .refl (l.beta a)))
  have rightBeta := DependentRules.Derivation.coreEq (DependentRules.typed_sides bEta).2
    (.lam dom cod right) (.beta (.lam .refl (r.beta b)))
  exact .trans aEta (.trans leftBeta (.trans (.lambdaEq dom cod bodies) (.symm (.trans bEta rightBeta))))

theorem function_bodies_across_domains (l r : UnderBinder) (formed : Formed u Γ)
    (f : Derives u Γ a (.pi A B)) (g : Derives u Γ b (.pi E C))
    (domains : DependentRules.Derivation u Γ (.conversion A E (.univ kd i)))
    (codomains : DependentRules.Derivation u (.ext Γ A) (.conversion B C (.univ kc j)))
    (functions : DependentRules.Derivation u Γ (.conversion (.pi A B) (.pi E C) (.univ k t)))
    (child : Trace u (.ext Γ A) (l.term a) (r.term b) B) (recorded : child.recordedArgument = true) :
    DependentRules.Derivation u Γ (.conversion a b (.pi A B)) :=
  transported_bodies l r formed f g domains codomains functions (recorded_argument_in_rules child recorded)

def Trace.familyBranch : Trace u Γ a b T → Bool
  | .heads _ _ child => child.familyBranch
  | .bothLambda _ _ child | .etaLeft _ _ child | .etaRight _ _ child => child.recordedArgument
  | .strict _ | .identical _ | .variable _ => true
  | .application .. => false

private theorem exposed_pi {A D : Tm n} {B E : Tm (n+1)}
    (h : Head.run fuel (.pi A B) [] = some (.pi D E,left)) : A = D ∧ B = E := by
  simpa [Head.run,Head.focus,Head.contract] using (congrArg (Option.map Prod.fst) h)

-- The projected comparison starts by reducing both subjects. Preserve their
-- respective native typings until its lambda or eta branch opens the binder.
theorem Trace.family_sound (tr : Trace u Γ a b T) (covered : tr.familyBranch = true) (formed : Formed u Γ)
    (native : T = .pi A B) (f : Derives u Γ a (.pi A B)) (g : Derives u Γ b (.pi E C))
    (domains : DependentRules.Derivation u Γ (.conversion A E (.univ kd i)))
    (codomains : DependentRules.Derivation u (.ext Γ A) (.conversion B C (.univ kc j)))
    (functions : DependentRules.Derivation u Γ (.conversion (.pi A B) (.pi E C) (.univ k t))) :
    DependentRules.Derivation u Γ (.conversion a b T) := by
  induction tr with
  | strict s =>
    cases native
    exact .strict (DependentRules.of_typing s) (DependentRules.of_typing f)
      (.convert (DependentRules.of_typing g) (.symm functions) (DependentRules.typed_sides functions).1)
  | identical e => cases e; cases native; exact .coreEq (DependentRules.of_typing f) (DependentRules.of_typing f) (.beta .refl)
  | «variable» e => cases e; cases native; exact .coreEq (DependentRules.of_typing f) (DependentRules.of_typing f) (.beta .refl)
  | heads lh rh child ih =>
    have hl := head_preserves formed f lh
    have hr := head_preserves formed g rh
    have inside := ih covered formed native hl hr domains codomains functions
    cases native
    have l := DependentRules.Derivation.coreEq (DependentRules.of_typing f) (DependentRules.of_typing hl)
      (.beta (ParamAgreement.run_compatible lh))
    have r := DependentRules.Derivation.coreEq (DependentRules.of_typing hr) (DependentRules.of_typing g)
      (.beta (ParamAgreement.run_compatible rh).symm)
    exact .trans l (.trans inside (.transportEq r (.symm functions) (DependentRules.typed_sides functions).1))
  | bothLambda e _ child _ | etaLeft e _ child _ | etaRight e _ child _ =>
    cases native
    obtain ⟨d,c⟩ := exposed_pi e
    cases d; cases c
    first
    | exact function_bodies_across_domains .body .body formed f g domains codomains functions child covered
    | exact function_bodies_across_domains .body .applyFresh formed f g domains codomains functions child covered
    | exact transported_bodies .applyFresh .body formed f g domains codomains functions
        (fun x y => .symm (recorded_argument_in_rules child covered y x))
  | application => contradiction

theorem function_bodies_at_pi_instances {Θ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (l r : UnderBinder) (formed : Formed u Γ) (telescope : Formed u Θ)
    (env : Coherence.Environment u Θ Γ σ τ)
    (dom : Derives u Θ A (.univ kd i)) (cod : Derives u (.ext Θ A) B (.univ kc j))
    (f : Derives u Γ a (sub σ (.pi A B))) (g : Derives u Γ b (sub τ (.pi A B)))
    (child : Trace u (.ext Γ (sub σ A)) (l.term a) (r.term b) (sub (upS σ) B))
    (recorded : child.recordedArgument = true) :
    DependentRules.Derivation u Γ (.conversion a b (sub σ (.pi A B))) := by
  obtain ⟨domains,codomains,functions⟩ := DependentRules.pi_instantiations telescope env dom cod
  exact function_bodies_across_domains l r formed f g domains codomains functions child recorded

def recordedApplication {Γ : Ctx n} (c : Cursor u Γ f g) (fn : Derives u Γ f F)
    (expose : Head.run fuel F [] = some (.pi Q C,left)) (tr : Trace u Γ x y Q) :
    Option (Cursor u Γ (.app f x) (.app g y)) := do
  let ⟨arg⟩ ← recordedArgument tr
  match schema : c.family with
  | .pi A B =>
    return c.advanceAt A B c.fuel (schema ▸ .beta .refl)
      (fun _ valid => schema ▸ valid) (fun formed _ env ⟨_,_,dom⟩ typed tx ty => by
        have align := (PiEquality.pi_injective (type_unique typed (at_exposed_type formed fn expose))).1
        exact arg align (Declarative.substitute dom _ Γ env.left) (env.terms dom) tx ty)
  | _ => none

abbrev Telescope := (m : Nat) × Tm m

def cursorTelescope (c : Cursor u Γ f g) : Telescope := ⟨c.arity,c.family⟩

theorem recordedApplication_advances (c : Cursor u Γ f g) (fn : Derives u Γ f F)
    (expose : Head.run fuel F [] = some (.pi Q C,left)) (tr : Trace u Γ x y Q)
    (shape : cursorTelescope c = ⟨m,.pi A B⟩) (eligible : tr.recordedArgument = true) :
    ∃ next, recordedApplication c fn expose tr = some next ∧ cursorTelescope next = ⟨m+1,B⟩ := by
  obtain ⟨ev,found⟩ := Option.isSome_iff_exists.mp (recordedArgument_present tr eligible)
  cases c with
  | mk arity telescope lhs rhs family budget sound =>
    simp only [cursorTelescope,Sigma.mk.injEq] at shape
    obtain ⟨rfl,types⟩ := shape
    cases eq_of_heq types
    simp [recordedApplication,found,Cursor.advanceAt,cursorTelescope]

private def atArgument (steps : Nat) (L : Tm n) (tr : Trace u Γ x y Q) (fuel : Nat) :
    Option { _rest : Nat // ∀ {k l}, Derives u Γ L (.univ k l) →
      Has u Γ x L → Has u Γ y L → Same u Γ x y L } :=
  match tr with
  | .strict sortedQ => do
    let ⟨rest,align⟩ ← ConversionDecision.termEquality steps L Q fuel
    return ⟨rest,fun s x y => .atType
      (.strict sortedQ (.coreConvert x align sortedQ) (.coreConvert y align sortedQ)) align.symm s⟩
  | other => (traceBeta other).map fun ⟨e⟩ => ⟨fuel,fun _ x y => .betaEq x y e⟩

private def directResult {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat)
    (T : Tm n) (fn : Same u Γ f g (.pi L C)) (args : Same u Γ x y L) (fuel : Nat) :
    Option (PLift (Same u Γ (.app f x) (.app g y) T)) := do
  let ⟨r₁,sx⟩ ← sorted formed steps depth (plug x C) fuel
  let ⟨r₂,sy⟩ ← sorted formed steps depth (plug y C) r₁
  let ⟨r₃,castY⟩ ← ConversionDecision.termEquality steps (plug y C) (plug x C) r₂
  let ⟨r₄,st⟩ ← sorted formed steps depth T r₃
  let ⟨_,goal⟩ ← ConversionDecision.termEquality steps (plug x C) T r₄
  return ⟨by
    obtain ⟨_,_,xs⟩ := sx
    obtain ⟨_,_,ys⟩ := sy
    obtain ⟨_,_,ts⟩ := st
    have left := Judgment.applyValue (same_typed fn).1 (same_typed args).1 xs
    have right := Judgment.applyValue (same_typed fn).2 (same_typed args).2 ys
    exact .atType (.app fn args left (.coreConvert right castY xs)) goal ts⟩

-- The type-valued lambda has the same universe as its result on both sides.
-- Applying it to the recorded arguments and contracting both redexes yields
-- equality of the two native codomains at that universe.
private theorem resultTypes {Δ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (tel : Formed u Δ) (formed : Formed u Γ) (env : Coherence.Environment u Δ Γ σ τ)
    (dom : Derives u Δ A (.univ kd i)) (cod : Derives u (.ext Δ A) B (.univ k l))
    (args : Same u Γ x y (sub σ A))
    (xs : Derives u Γ (plug x (sub (upS σ) B)) (.univ k l))
    (ys : Derives u Γ (plug y (sub (upS τ) B)) (.univ k l)) :
    Same u Γ (plug x (sub (upS σ) B)) (plug y (sub (upS τ) B)) (.univ k l) := by
  obtain ⟨_,_,universeAtBinder⟩ := regularity (.ext tel dom) cod
  obtain ⟨_,_,universeAtApplication⟩ := regularity formed xs
  have family := env.terms (Derives.lam dom universeAtBinder cod)
  have left : Has u Γ (.app (sub σ (.lam A B)) x) (.univ k l) :=
    Judgment.applyValue (same_typed family).1 (same_typed args).1 universeAtApplication
  have right : Has u Γ (.app (sub τ (.lam A B)) y) (.univ k l) :=
    Judgment.applyValue (same_typed family).2 (same_typed args).2 universeAtApplication
  have applied := Judgment.app family args left right
  exact .trans (.symm (.betaEq left (.base xs) .contract))
    (.trans applied (.betaEq right (.base ys) .contract))

private def atUniverse {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat) (t : Tm n)
    (k : Kind) (l : Level) (fuel : Nat) :
    Option { _rest : Nat // Derives u Γ t (.univ k l) } :=
  match eq : Certificate.checkType u steps depth depth Γ t (.univ k l) fuel with
  | some rest => some ⟨rest,(Certificate.check_sound u _ _ _ _ _ _ _ _ formed eq).1⟩
  | none => none

-- Recover equality of the complete applications even if the fresh variable
-- has ordinary typing at only one of the function domains. Form both applied
-- codomains independently before transporting the right application.
def contextualApplication {Γ : Ctx n} (formed : Formed u Γ) (steps depth : Nat) (f g x y T : Tm n)
    (c : Cursor u Γ f g) (args : Trace u Γ x y Q) :
    Option (PLift (Same u Γ (.app f x) (.app g y) T)) := do
  let ⟨r₁,tf⟩ ← typable formed steps depth f c.fuel
  let ⟨r₂,tg⟩ ← typable formed steps depth g r₁
  match expose : Head.run r₂ c.family [] with
  | some (.pi A B,r₃) => do
    match ds : asSort (Ordinary.engine u (ConversionDecision.decision steps) depth c.telescope A r₃) with
    | some (_,_,r₄) => do
      let L := sub c.lhs A
      let R := sub c.rhs A
      let C := sub (upS c.lhs) B
      let ⟨r₅,tx⟩ ← atDomain formed steps depth x L R r₄
      let ⟨r₆,ty⟩ ← atDomain formed steps depth y L R r₅
      let ⟨afterArg,arg⟩ ← atArgument steps L args r₆
      let D := sub (upS c.rhs) B
      let ⟨telescope,env,familySort,_,nativeRight,compared⟩ := c.sound formed tf tg
      have dom := (sort_correct (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ telescope) ds).1
      have sd := Declarative.substitute dom c.lhs Γ env.left
      have domains := env.terms dom
      have arguments := arg sd (tx sd domains) (ty sd domains)
      have piSort : Sorted u c.telescope (.pi A B) := by
        obtain ⟨_,_,s⟩ := familySort
        exact ⟨_,_,head_preserves telescope s expose⟩
      have functions : Same u Γ f g (.pi L C) := by
        obtain ⟨_,_,s⟩ := piSort
        exact .atType compared ((Equal.beta (ParamAgreement.run_compatible expose)).subst c.lhs)
          (Declarative.substitute s _ _ env.left)
      (directResult formed steps depth T functions arguments afterArg).orElse fun _ => do
        match bs : asSort (Ordinary.engine u (ConversionDecision.decision steps) depth (.ext c.telescope A) B afterArg) with
        | some (kc,j,r₇) => do
          let ⟨r₈,xs⟩ ← atUniverse formed steps depth (plug x C) kc j r₇
          let ⟨r₉,ys⟩ ← atUniverse formed steps depth (plug y D) kc j r₈
          let ⟨r₁₀,st⟩ ← sorted formed steps depth T r₉
          let ⟨_,goal⟩ ← ConversionDecision.termEquality steps (plug y D) T r₁₀
          return ⟨by
            have cod := (sort_correct (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ (.ext telescope dom)) bs).1
            have types := resultTypes telescope formed env dom cod arguments xs ys
            have rightFn : Has u Γ g (.pi R D) := by
              obtain ⟨_,_,s⟩ := piSort
              exact .base (.convert nativeRight
                ((Equal.beta (ParamAgreement.run_compatible expose)).subst c.rhs) (Declarative.substitute s _ _ env.right))
            have left := Judgment.applyValue (same_typed functions).1 (same_typed arguments).1 xs
            have right := Judgment.applyValue rightFn
              (.convert (same_typed arguments).2 domains (Declarative.substitute dom _ _ env.right)) ys
            have eq := Judgment.app functions arguments left (.convert right (.symm types) xs)
            obtain ⟨_,_,ts⟩ := st
            exact .atType (.transportEq eq types ys) goal ts⟩
        | none => none
    | none => none
  | _ => none

#print axioms contextualApplication
#print axioms recordedApplication_advances
#print axioms function_bodies_across_domains
#print axioms function_bodies_at_pi_instances
end Omega.FormationTyping.RecursiveDecision
