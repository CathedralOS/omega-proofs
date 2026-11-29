import NeutralConversion
import RecursiveSoundness

namespace Omega.FormationTyping.FunctionEtaCertificate
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping.Declarative

abbrev Checked (u : Nat) (Γ : Ctx n) (t T : Tm n) := Contextual.Has u Γ t T

private abbrev Answer (u : Nat) (Γ : Ctx n) (t T : Tm n) :=
  Option { _left : Nat // Checked u Γ t T ∧ Sorted u Γ T }

private def inferSort (u steps depth : Nat) (Γ : Ctx n) (T : Tm n) (fuel : Nat) :
    Option { r : Kind × Level × Nat // Formed u Γ → Derives u Γ T (.univ r.1 r.2.1) } :=
  match h : asSort (Ordinary.engine u (ConversionDecision.decision steps) depth Γ T fuel) with
  | none => none
  | some (k,l,left) => some ⟨(k,l,left),fun formed =>
    (sort_correct (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed) h).1⟩

inductive Comparison where
  | projected
  | extended

def compareTypes (mode : Comparison) (u limit steps depth rounds : Nat) (Γ : Ctx n)
    (formed : Formed u Γ) (actual T : Tm n) (k : Kind) (l : Level)
    (target : Derives u Γ T (.univ k l)) (fuel : Nat) :
    Option { _left : Nat // Contextual.Same u Γ actual T (.univ k l) } :=
  let remaining : Unit → Option { _left : Nat // Contextual.Same u Γ actual T (.univ k l) } := fun () => match mode with
    | .projected => none
    | .extended =>
      match c : NeutralConversion.publicCompare u limit steps depth rounds Γ actual T (.univ k l) fuel with
      | none => none
      | some left => some ⟨left,(NeutralConversion.public_sound formed c).2⟩
  -- The target was sorted by this check. Establish the same universe for
  -- the inferred type before using either public operand.
  match inf : Certificate.checkType u steps depth rounds Γ actual (.univ k l) fuel with
  | none => remaining ()
  | some rest =>
    match RecursiveDecision.judgeAt formed steps depth limit actual T (.univ k l) rest
      (Certificate.check_sound u _ _ _ _ _ _ _ _ formed inf).1 target with
    | .proved left proof => some ⟨left,proof.2⟩
    | .unequal _ _ => none
    | .missingEvidence => remaining ()

theorem compareTypes_refuses {Γ : Ctx n} (mode : Comparison) (formed : Formed u Γ)
    (target : Derives u Γ T (.univ k l))
    (admit : Certificate.checkType u steps depth rounds Γ actual (.univ k l) fuel = some rest)
    (refusal : RecursiveDecision.run u steps depth limit Γ actual T (.univ k l) rest = some (false,left)) :
    compareTypes mode u limit steps depth rounds Γ formed actual T k l target fuel = none := by
  unfold compareTypes
  dsimp only
  split
  · rename_i h
    rw [h] at admit
    contradiction
  · rename_i budget h
    obtain rfl := Option.some.inj (h.symm.trans admit)
    rw [RecursiveDecision.judgeAt_unequal formed _ target refusal]

private def fallback (mode : Comparison) (u limit steps depth rounds : Nat) (Γ : Ctx n)
    (formed : Formed u Γ) (t T : Tm n) (k : Kind) (l : Level)
    (sorted : Derives u Γ T (.univ k l)) (fuel : Nat) : Answer u Γ t T := do
  match h : Ordinary.engine u (ConversionDecision.decision steps) depth Γ t fuel with
  | none => none
  | some (actual,left) =>
    let ⟨remaining,conv⟩ ← compareTypes mode u limit steps depth rounds Γ formed actual T k l sorted left
    have inferred := (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed h).1
    return ⟨remaining,.convert (.base inferred) conv sorted,_,_,sorted⟩

-- An annotation equal to the expected domain already has its formation
-- derivation. Every other annotation must first check at the same universe.
private def annotation (u steps depth rounds : Nat) (Γ : Ctx n) (D A : Tm n)
    (k : Kind) (l : Level) (fuel : Nat) :
    Option { _left : Nat // Formed u Γ → Derives u Γ A (.univ k l) → Derives u Γ D (.univ k l) } :=
  if same : SpineInference.sameTerm D A = true then
    some ⟨fuel,fun _ typed => (SpineInference.term_equal _ _).mp same ▸ typed⟩
  else
    match h : Certificate.checkType u steps depth rounds Γ D (.univ k l) fuel with
    | none => none
    | some left => some ⟨left,fun formed _ => (Certificate.check_sound u _ _ _ _ _ _ _ _ formed h).1⟩

private def checkLambda (u steps depth rounds : Nat)
    (rec : {n : Nat} → (Γ : Ctx n) → Formed u Γ → (t T : Tm n) → Nat → Answer u Γ t T)
    (Γ : Ctx n) (formed : Formed u Γ) (D : Tm n) (b : Tm (n+1)) (T A : Tm n) (B : Tm (n+1))
    (target : Derives u Γ T (.univ k l))
    (expose : Head.run start T [] = some (.pi A B,fuel)) : Answer u Γ (.lam D b) T := do
  let ⟨(kd,i,r₁),domain⟩ ← inferSort u steps depth Γ A fuel
  let ⟨r₂,ann⟩ ← annotation u steps depth rounds Γ D A kd i r₁
  let ⟨r₃,sameDomain⟩ ← ConversionDecision.termEquality steps D A r₂
  have dom := ann formed (domain formed)
  let ⟨last,body⟩ ← rec (.ext Γ D) (.ext formed dom) b B r₃
  return ⟨last,by
    obtain ⟨checked,_,_,cod⟩ := body
    have eq : Equal (.pi D B) T := (Equal.pi sameDomain (.beta .refl)).trans
      (.beta (ParamAgreement.run_compatible expose).symm)
    exact ⟨.coreConvert (.lam dom cod checked) eq target,_,_,target⟩⟩

private def check (mode : Comparison) (u limit steps depth rounds : Nat) : Nat → {n : Nat} →
    (Γ : Ctx n) → Formed u Γ → (t T : Tm n) → Nat → Answer u Γ t T
  | 0,_,_,_,_,_,_ => none
  | r+1,_,Γ,ctx,t,T,fuel => do
    let ⟨(k,l,left),formed⟩ ← inferSort u steps depth Γ T fuel
    match (dependent := true) t with
    | .lam D b =>
      match exposed : Head.run left T [] with
      | none => none
      | some (.pi A B,_) => checkLambda u steps depth rounds (@check mode u limit steps depth rounds r) Γ ctx D b T A B (formed ctx) exposed
      | some (_,more) => fallback mode u limit steps depth rounds Γ ctx (.lam D b) T k l (formed ctx) more
    | t => fallback mode u limit steps depth rounds Γ ctx t T k l (formed ctx) left

def checkClosedWith (mode : Comparison) (limit steps depth rounds fuel : Nat) (w T : Tm 0) : Option Nat :=
  (check mode 0 limit steps depth rounds rounds .empty .empty w T fuel).map Subtype.val

abbrev checkClosed := checkClosedWith .extended

theorem check_closed_sound (ok : checkClosedWith mode limit steps depth rounds fuel w T = some last) :
    Checked 0 .empty w T ∧ Sorted 0 .empty T := by
  cases e : check mode 0 limit steps depth rounds rounds .empty .empty w T fuel with
  | none => simp [checkClosedWith,e] at ok
  | some r => exact r.property

def receiveWith (mode : Comparison) (limit steps depth rounds : Nat) (request attached witness : Tm 0) (fuel : Nat) : Option Nat := do
  if SpineInference.sameTerm request attached then
    checkClosedWith mode limit steps depth rounds fuel witness attached
  else none

abbrev receive := receiveWith .extended

theorem exact_closed_request (ok : receiveWith mode limit steps depth rounds request attached witness fuel = some last) :
    request = attached ∧ Checked 0 .empty witness request ∧ Sorted 0 .empty request := by
  cases same : SpineInference.sameTerm request attached with
  | false => simp [receiveWith,same] at ok
  | true =>
    obtain rfl := (SpineInference.term_equal _ _).mp same
    exact ⟨rfl,check_closed_sound (by simpa [receiveWith,same] using ok)⟩

#print axioms compareTypes_refuses
#print axioms check_closed_sound
#print axioms exact_closed_request
end Omega.FormationTyping.FunctionEtaCertificate
