import Coherence
import FunctionEta

namespace Omega.FormationTyping.NeutralConversion
open Omega.Dependent Omega.IndexTyping Declarative Contextual Coherence

-- One telescope supplies both applications. Its substitutions store each
-- argument at its own type. The soundness field recovers their coherence
-- from independently established typing of the two terms.
structure Cursor (u : Nat) (Γ : Ctx n) (f g : Tm n) where
  arity : Nat
  telescope : Ctx arity
  lhs : Sub arity n
  rhs : Sub arity n
  family : Tm arity
  fuel : Nat
  sound : Formed u Γ → Typable u Γ f → Typable u Γ g →
    Formed u telescope ∧ Environment u telescope Γ lhs rhs ∧ Sorted u telescope family ∧
    Derives u Γ f (sub lhs family) ∧ Derives u Γ g (sub rhs family) ∧ Same u Γ f g (sub lhs family)

private def startAtVariable (u : Nat) (Γ : Ctx n) (i : Fin n) (fuel : Nat) : Cursor u Γ (.var i) (.var i) :=
  ⟨n,Γ,Tm.var,Tm.var,Γ.get i,fuel,by
    intro formed _ _
    rw [sub_vars]
    exact ⟨formed,identity _,formed.lookup _,.var _,.var _,.known (.core (.var _) (.var _) (.beta .refl))⟩⟩

abbrev ArgEvidence (u : Nat) (Γ : Ctx n) (x y L R : Tm n) (k : Kind) (l : Level) :=
  Formed u Γ → Derives u Γ x L → Derives u Γ y R → Derives u Γ L (.univ k l) →
    Same u Γ L R (.univ k l) → Same u Γ x y L

private def argument (u limit steps depth rounds : Nat) (Γ : Ctx n) (x y L R : Tm n)
    (k : Kind) (l : Level) (fuel : Nat) : Option { _left : Nat // ArgEvidence u Γ x y L R k l } :=
  match k with
  | .strict => some ⟨fuel,fun _ tx ty sorted eq => .strict sorted (.base tx) (.convert (.base ty) (.symm eq) sorted)⟩
  | .relevant =>
    match h : FunctionEta.publicCompare u limit steps depth rounds Γ x y L fuel with
    | none => none
    | some left => some ⟨left,fun formed _ _ _ _ => .known (FunctionEta.public_sound formed h).2⟩

-- The two applications retain their independently assigned types. Equality
-- of the next arguments extends the same dependent substitution on both sides.
def Cursor.advanceAt {Γ : Ctx n} (c : Cursor u Γ f g) (A : Tm c.arity) (B : Tm (c.arity+1)) (last : Nat)
    (reduce : Equal c.family (.pi A B))
    (formedPi : Formed u c.telescope → Sorted u c.telescope c.family → Sorted u c.telescope (.pi A B))
    (compare : Formed u Γ → Formed u c.telescope → Environment u c.telescope Γ c.lhs c.rhs → Sorted u c.telescope A →
      Derives u Γ f (sub c.lhs (.pi A B)) → Derives u Γ x (sub c.lhs A) →
      Derives u Γ y (sub c.rhs A) → Same u Γ x y (sub c.lhs A)) :
    Cursor u Γ (.app f x) (.app g y) :=
  ⟨c.arity+1,.ext c.telescope A,push x c.lhs,push y c.rhs,B,last,by
    intro formed left right
    obtain ⟨lt,lapp⟩ := left
    obtain ⟨rt,rapp⟩ := right
    obtain ⟨tel,env,sorted,lf,rf,functions⟩ := c.sound formed (app_function_typable lapp) (app_function_typable rapp)
    obtain ⟨_,_,piSort⟩ := formedPi tel sorted
    obtain ⟨⟨_,_,domain⟩,⟨kb,j,cod⟩⟩ := pi_parts piSort
    have leftPi := Declarative.substitute piSort c.lhs Γ env.left
    have rightPi := Declarative.substitute piSort c.rhs Γ env.right
    have leftFn := Derives.convert lf (reduce.subst c.lhs) leftPi
    have rightFn := Derives.convert rf (reduce.subst c.rhs) rightPi
    have fn := Judgment.atType functions (reduce.subst c.lhs) leftPi
    have tx := (application_parts formed lapp leftFn).1
    have ty := (application_parts formed rapp rightFn).1
    have args := compare formed tel env ⟨_,_,domain⟩ leftFn tx ty
    have more := Coherence.extend tel env domain tx ty args
    have lhs := Derives.app leftFn tx
    have rhs := Derives.app rightFn ty
    change Derives u Γ _ (plug x (sub (upS c.lhs) B)) at lhs
    change Derives u Γ _ (plug y (sub (upS c.rhs) B)) at rhs
    rw [instantiate] at lhs rhs
    have resultSort := Declarative.substitute cod _ Γ more.left
    have rightAtLeft := Judgment.convert (.base rhs) (.symm (more.terms cod)) resultSort
    refine ⟨.ext tel domain,more,⟨kb,j,cod⟩,lhs,rhs,?_⟩
    change Same u Γ _ _ (sub (push x c.lhs) B)
    rw [← instantiate] at lhs rightAtLeft ⊢
    exact .app fn args (.base lhs) rightAtLeft⟩

def advanceWith (u steps depth : Nat) (Γ : Ctx n) (f g x y : Tm n)
    (c : Cursor u Γ f g)
    (compareArg : (L R : Tm n) → (k : Kind) → (l : Level) → Nat →
      Option { _left : Nat // ArgEvidence u Γ x y L R k l }) : Option (Cursor u Γ (.app f x) (.app g y)) := do
  match expose : Head.run c.fuel c.family [] with
  | some (.pi A B,r) =>
    match ds : asSort (Ordinary.engine u (ConversionDecision.decision steps) depth c.telescope A r) with
    | none => none
    | some (k,l,next) => do
      let ⟨last,compare⟩ ← compareArg (sub c.lhs A) (sub c.rhs A) k l next
      return c.advanceAt A B last (.beta (ParamAgreement.run_compatible expose))
        (fun tel ⟨k,l,s⟩ => ⟨k,l,head_preserves tel s expose⟩)
        (fun formed tel env _ _ tx ty => by
          have dom := (sort_correct (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ tel) ds).1
          exact compare formed tx ty (Declarative.substitute dom _ Γ env.left) (env.terms dom))
  | _ => none

private def spine (u limit steps depth rounds : Nat) (Γ : Ctx n) :
    Nat → (f g : Tm n) → Nat → Option (Cursor u Γ f g)
  | 0,_,_,_ => none
  | _+1,.var i,.var j,fuel => if e : i = j then some (e ▸ startAtVariable u Γ i fuel) else none
  | d+1,.app f x,.app g y,fuel => do
    let c ← spine u limit steps depth rounds Γ d f g fuel
    advanceWith u steps depth Γ f g x y c (argument u limit steps depth rounds Γ x y)
  | _+1,_,_,_ => none

private def compared (u limit steps depth rounds : Nat) (Γ : Ctx n) (f g T : Tm n) (fuel : Nat) :
    Option { _left : Nat // Formed u Γ → Derives u Γ f T → Derives u Γ g T → Same u Γ f g T } := do
  let c ← spine u limit steps depth rounds Γ limit f g fuel
  return ⟨c.fuel,by
    intro formed tf tg
    obtain ⟨_,_,_,left,_,eq⟩ := c.sound formed ⟨_,tf⟩ ⟨_,tg⟩
    obtain ⟨_,_,s⟩ := regularity formed tf
    exact .atType eq (type_unique left tf) s⟩

private def admitted (u limit steps depth rounds : Nat) (Γ : Ctx n) (f g T : Tm n) (fuel : Nat) :
    Option { _left : Nat // Formed u Γ → Sorted u Γ T ∧ Same u Γ f g T } :=
  match l : Certificate.checkType u steps depth rounds Γ f T fuel with
  | none => none
  | some mid =>
    match r : Certificate.checkType u steps depth rounds Γ g T mid with
    | none => none
    | some rest => do
      let ⟨last,eq⟩ ← compared u limit steps depth rounds Γ f g T rest
      return ⟨last,fun formed => by
        obtain ⟨tf,sorted⟩ := Certificate.check_sound u _ _ _ _ _ _ _ _ formed l
        exact ⟨sorted,eq formed tf (Certificate.check_sound u _ _ _ _ _ _ _ _ formed r).1⟩⟩

-- Replay variable-headed applications at their two independently assigned
-- types. Other constructors continue through the ordinary typed comparator.
def spineCompare (u limit steps depth rounds : Nat) (Γ : Ctx n) (f g T : Tm n) (fuel : Nat) : Option Nat :=
  (admitted u limit steps depth rounds Γ f g T fuel).map Subtype.val

theorem spine_sound (formed : Formed u Γ)
    (ok : spineCompare u limit steps depth rounds Γ f g T fuel = some last) :
    Sorted u Γ T ∧ Same u Γ f g T := by
  cases checked : admitted u limit steps depth rounds Γ f g T fuel with
  | none => simp [spineCompare,checked] at ok
  | some p => exact p.property formed

private def isApplication : Tm n → Bool
  | .app _ _ => true
  | _ => false

def publicCompare (u limit steps depth rounds : Nat) (Γ : Ctx n) (f g T : Tm n) (fuel : Nat) : Option Nat :=
  let ordinary := fun () => FunctionEta.publicCompare u limit steps depth rounds Γ f g T fuel
  if isApplication f && isApplication g then
    (spineCompare u limit steps depth rounds Γ f g T fuel).orElse ordinary
  else ordinary ()

theorem public_sound (formed : Formed u Γ)
    (ok : publicCompare u limit steps depth rounds Γ f g T fuel = some last) :
    Sorted u Γ T ∧ Same u Γ f g T := by
  have ordinary (old : FunctionEta.publicCompare u limit steps depth rounds Γ f g T fuel = some last) :
      Sorted u Γ T ∧ Same u Γ f g T := by
    obtain ⟨sorted,eq⟩ := FunctionEta.public_sound formed old
    exact ⟨sorted,.known eq⟩
  by_cases apps : (isApplication f && isApplication g) = true
  · cases observe : spineCompare u limit steps depth rounds Γ f g T fuel with
    | some r => exact spine_sound formed observe
    | none => exact ordinary (by simpa [publicCompare,apps,observe] using ok)
  · exact ordinary (by simpa [publicCompare,apps] using ok)

#print axioms spine_sound
#print axioms public_sound
end Omega.FormationTyping.NeutralConversion
