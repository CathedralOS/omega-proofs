import TypeUniqueness
import TypedEta
import FunctionCertificate

namespace Omega.FormationTyping.FunctionEta
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping.Declarative

abbrev Evidence (u : Nat) (Γ : Ctx n) (a b T : Tm n) :=
  Formed u Γ → Derives u Γ a T → Derives u Γ b T → Converts u Γ a b T

private abbrev Answer (u : Nat) (Γ : Ctx n) (a b T : Tm n) := Option { _left : Nat // Evidence u Γ a b T }

private theorem from_heads (aHead : Head.run fuel a [] = some (h,mid))
    (bHead : Head.run mid b [] = some (j,rest)) (child : Evidence u Γ h j T) : Evidence u Γ a b T := by
  intro formed ta tb
  have th := head_preserves formed ta aHead
  have tj := head_preserves formed tb bHead
  exact (Converts.core ta th (.beta (ParamAgreement.run_compatible aHead))).trans
    ((child formed th tj).trans (.core tj tb (.beta (ParamAgreement.run_compatible bHead).symm)))

private theorem at_function (h : Head.run fuel T [] = some (.pi A B,left))
    (child : Evidence u (.ext Γ A) (bodyAt a) (bodyAt b) B) : Evidence u Γ a b T := by
  intro formed ta tb
  obtain ⟨_,_,sorted⟩ := regularity formed ta
  have piSort := head_preserves formed sorted h
  have eq := Equal.beta (ParamAgreement.run_compatible h)
  have f := Derives.convert ta eq piSort
  have g := Derives.convert tb eq piSort
  obtain ⟨_,_,domain⟩ := (pi_parts piSort).1
  exact .atType (from_bodies formed f g (child (.ext formed domain)
    (body_typed formed f) (body_typed formed g))) eq.symm sorted

private def isLambda : Tm n → Bool
  | .lam _ _ => true
  | _ => false

-- The production arm compares the lambda's body first in either orientation.
-- Swapping a right-hand lambda back uses symmetry of typed conversion.
private def compareBodies
    (rec : {m : Nat} → (Δ : Ctx m) → (a b T : Tm m) → Nat → Answer u Δ a b T)
    (Γ : Ctx n) (a b T : Tm n) (fuel : Nat) : Answer u Γ a b T := do
  match h : Head.run fuel T [] with
  | some (.pi A B,left) => do
    if isLambda a then
      let ⟨r,ok⟩ ← rec (.ext Γ A) (bodyAt a) (bodyAt b) B left
      return ⟨r,at_function h ok⟩
    else
      let ⟨r,ok⟩ ← rec (.ext Γ A) (bodyAt b) (bodyAt a) B left
      return ⟨r,at_function h (fun ctx x y => (ok ctx y x).symm)⟩
  | _ => none

-- Identical function heads inherit the left function's inferred type.
-- Different heads need independent evidence that the right function also
-- inhabits that type before comparing their arguments at its domain.
private def rightFunction (u steps depth rounds : Nat) (Γ : Ctx n) (f g T : Tm n) (fuel : Nat) :
    Option { _left : Nat // Formed u Γ → Derives u Γ f T → Derives u Γ g T } :=
  if h : SpineInference.sameTerm f g = true then
    some ⟨fuel,fun _ tf => (SpineInference.term_equal f g).mp h ▸ tf⟩
  else
    match h : Certificate.checkType u steps depth rounds Γ g T fuel with
    | none => none
    | some left => some ⟨left,fun formed _ => (Certificate.check_sound u _ _ _ _ _ _ _ _ formed h).1⟩

private def application (u steps depth rounds : Nat)
    (rec : {m : Nat} → (Δ : Ctx m) → (a b T : Tm m) → Nat → Answer u Δ a b T)
    (Γ : Ctx n) (f a g b T : Tm n) (fuel : Nat) : Answer u Γ (.app f a) (.app g b) T := do
  match inf : Ordinary.engine u (ConversionDecision.decision steps) depth Γ f fuel with
  | none => none
  | some (F,afterFn) =>
    match norm : Head.run afterFn F [] with
    | some (.pi A B,afterPi) => do
      let ⟨afterArgs,args⟩ ← rec Γ a b A afterPi
      let ⟨afterRight,gChecked⟩ ← rightFunction u steps depth rounds Γ f g F afterArgs
      let ⟨left,fns⟩ ← rec Γ f g F afterRight
      return ⟨left,by
        intro formed lhs rhs
        have tf := (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed inf).1
        have tg := gChecked formed tf
        obtain ⟨_,_,fsort⟩ := regularity formed tf
        have piSort := head_preserves formed fsort norm
        have eq := Equal.beta (ParamAgreement.run_compatible norm)
        have fn := Converts.atType (fns formed tf tg) eq piSort
        obtain ⟨ta,fiber⟩ := application_parts formed lhs fn.typed.1
        have tb := (application_parts formed rhs fn.typed.2).1
        obtain ⟨_,_,family⟩ := (pi_parts piSort).2
        have right := Derives.convert rhs fiber.symm (applied_family family ta)
        obtain ⟨_,_,target⟩ := regularity formed lhs
        exact .atType (.app fn (args formed ta tb) right) fiber target⟩
    | _ => none

private def heads (u steps depth rounds : Nat)
    (rec : {m : Nat} → (Δ : Ctx m) → (a b T : Tm m) → Nat → Answer u Δ a b T)
    (Γ : Ctx n) (a b T : Tm n) (fuel : Nat) : Answer u Γ a b T := do
  if same : SpineInference.sameTerm a b = true then
    have eq := (SpineInference.term_equal a b).mp same
    return ⟨fuel,fun _ ta tb => .core ta tb (eq ▸ Equal.beta .refl)⟩
  else if isLambda a || isLambda b then compareBodies (@rec) Γ a b T fuel
  else
    match h₁ : a,h₂ : b with
    | .app f x,.app g y =>
      let ⟨left,child⟩ ← application u steps depth rounds (@rec) Γ f x g y T fuel
      return ⟨left,by simpa only [h₁,h₂] using child⟩
    | _,_ =>
      let ⟨left,e⟩ ← ConversionDecision.termEquality steps a b fuel
      return ⟨left,fun _ ta tb => .core ta tb e⟩

-- Public conversion can reuse the sort obtained before checking the two
-- operands. An internal query infers the sort of its own shared type.
private def resume (u steps depth rounds : Nat)
    (rec : {m : Nat} → (Δ : Ctx m) → (a b T : Tm m) → Nat → Answer u Δ a b T)
    (Γ : Ctx n) (a b T : Tm n) (k : Kind) (l : Level)
    (sort : Formed u Γ → Derives u Γ T (.univ k l)) (fuel : Nat) : Answer u Γ a b T := do
  match (dependent := true) k with
  | .strict => return ⟨fuel,fun formed ta tb => .strict (sort formed) ta tb⟩
  | .relevant =>
    if same : SpineInference.sameTerm a b = true then
      have eq := (SpineInference.term_equal a b).mp same
      return ⟨fuel,fun _ ta tb => .core ta tb (eq ▸ Equal.beta .refl)⟩
    else
      match ha : Head.run fuel a [] with
      | none => none
      | some (h,mid) =>
        match hb : Head.run mid b [] with
        | none => none
        | some (j,rest) => do
          let ⟨r,ok⟩ ← heads u steps depth rounds (@rec) Γ h j T rest
          return ⟨r,from_heads ha hb ok⟩

private def compare (u steps depth rounds : Nat) : (limit : Nat) → {n : Nat} →
    (Γ : Ctx n) → (a b T : Tm n) → Nat → Answer u Γ a b T
  | 0,_,_,_,_,_,_ => none
  | limit+1,_,Γ,a,b,T,fuel =>
    match h : asSort (Ordinary.engine u (ConversionDecision.decision steps) depth Γ T fuel) with
    | none => none
    | some (k,l,more) => resume u steps depth rounds (@compare u steps depth rounds limit) Γ a b T k l
        (fun formed => (sort_correct (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed) h).1) more

private def publicEvidence (u limit steps depth rounds : Nat) (Γ : Ctx n) (a b T : Tm n) (fuel : Nat) :
    Option { _left : Nat // Formed u Γ → Sorted u Γ T ∧ Converts u Γ a b T } :=
  match hs : asSort (Ordinary.engine u (ConversionDecision.decision steps) depth Γ T fuel) with
  | none => none
  | some (k,l,left) =>
    match ha : Certificate.checkType u steps depth rounds Γ a T left with
    | none => none
    | some mid =>
      match hb : Certificate.checkType u steps depth rounds Γ b T mid with
      | none => none
      | some rest => do
        let formedSort := fun (formed : Formed u Γ) =>
          (sort_correct (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed) hs).1
        let ⟨r,ok⟩ ← resume u steps depth rounds (@compare u steps depth rounds limit) Γ a b T k l formedSort rest
        return ⟨r,fun formed => ⟨⟨_,_,formedSort formed⟩,ok formed (Certificate.check_sound u _ _ _ _ _ _ _ _ formed ha).1
          (Certificate.check_sound u _ _ _ _ _ _ _ _ formed hb).1⟩⟩

def publicCompare (u limit steps depth rounds : Nat) (Γ : Ctx n) (a b T : Tm n) (fuel : Nat) : Option Nat :=
  (publicEvidence u limit steps depth rounds Γ a b T fuel).map Subtype.val

theorem public_sound (formed : Formed u Γ)
    (ok : publicCompare u limit steps depth rounds Γ a b T fuel = some last) :
    Sorted u Γ T ∧ Converts u Γ a b T := by
  cases report : publicEvidence u limit steps depth rounds Γ a b T fuel with
  | none => simp [publicCompare,report] at ok
  | some r => exact r.property formed

theorem refuses_untyped (formed : Formed u Γ) (bad : ¬(Derives u Γ a T ∧ Derives u Γ b T)) :
    publicCompare u limit steps depth rounds Γ a b T fuel = none := by
  cases check : publicCompare u limit steps depth rounds Γ a b T fuel with
  | none => rfl
  | some _ => exact False.elim (bad (public_sound formed check).2.typed)

theorem relevant_type_cannot_trigger_strict (ty : Derives u Γ T (.univ .relevant i)) :
    ¬ Derives u Γ T (.univ .strict j) := by
  intro other
  have kinds := (PiEquality.univ_injective (type_unique ty other)).1
  contradiction

#print axioms public_sound
#print axioms refuses_untyped
#print axioms relevant_type_cannot_trigger_strict
end Omega.FormationTyping.FunctionEta
