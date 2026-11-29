import FunctionEta

namespace Omega.FormationTyping.FunctionEtaCertificate
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping.Declarative
open Omega.FormationTyping.FunctionEta (Converts)

-- Typing can use the checked conversion of two types at a shared universe.
-- Each use carries the witness's previous typing and the conversion derivation.
inductive Checked (u : Nat) : {n : Nat} → Ctx n → Tm n → Tm n → Prop where
  | base : Derives u Γ t T → Checked u Γ t T
  | convert : Checked u Γ t S → Converts u Γ S T (.univ k l) → Checked u Γ t T
  | coreConvert : Checked u Γ t S → Equal S T → Derives u Γ T (.univ k l) → Checked u Γ t T
  | lam : Derives u Γ A (.univ kd i) → Derives u (.ext Γ A) B (.univ kc j) →
      Checked u (.ext Γ A) b B → Checked u Γ (.lam A b) (.pi A B)

private abbrev Answer (u : Nat) (Γ : Ctx n) (t T : Tm n) :=
  Option { _left : Nat // Formed u Γ → Checked u Γ t T ∧ Sorted u Γ T }

private def inferSort (u steps depth : Nat) (Γ : Ctx n) (T : Tm n) (fuel : Nat) :
    Option { r : Kind × Level × Nat // Formed u Γ → Derives u Γ T (.univ r.1 r.2.1) } :=
  match h : asSort (Ordinary.engine u (ConversionDecision.decision steps) depth Γ T fuel) with
  | none => none
  | some (k,l,left) => some ⟨(k,l,left),fun formed =>
    (sort_correct (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed) h).1⟩

private def fallback (u limit steps depth rounds : Nat) (Γ : Ctx n) (t T : Tm n)
    (k : Kind) (l : Level) (fuel : Nat) : Answer u Γ t T :=
  match h : Ordinary.engine u (ConversionDecision.decision steps) depth Γ t fuel with
  | none => none
  | some (actual,left) =>
    match c : FunctionEta.publicCompare u limit steps depth rounds Γ actual T (.univ k l) left with
    | none => none
    | some remaining => some ⟨remaining,by
      intro formed
      have inferred := (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ formed h).1
      have conv := (FunctionEta.public_sound formed c).2
      exact ⟨.convert (.base inferred) conv,_,_,conv.typed.2⟩⟩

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
    (rec : {n : Nat} → (Γ : Ctx n) → (t T : Tm n) → Nat → Answer u Γ t T)
    (Γ : Ctx n) (D : Tm n) (b : Tm (n+1)) (T A : Tm n) (B : Tm (n+1))
    (target : Formed u Γ → Derives u Γ T (.univ k l))
    (expose : Head.run start T [] = some (.pi A B,fuel)) : Answer u Γ (.lam D b) T := do
  let ⟨(kd,i,r₁),domain⟩ ← inferSort u steps depth Γ A fuel
  let ⟨r₂,ann⟩ ← annotation u steps depth rounds Γ D A kd i r₁
  let ⟨r₃,sameDomain⟩ ← ConversionDecision.termEquality steps D A r₂
  let ⟨last,body⟩ ← rec (.ext Γ D) b B r₃
  return ⟨last,by
    intro formed
    have dom := ann formed (domain formed)
    obtain ⟨checked,_,_,cod⟩ := body (.ext formed dom)
    have eq : Equal (.pi D B) T := (Equal.pi sameDomain (.beta .refl)).trans
      (.beta (ParamAgreement.run_compatible expose).symm)
    exact ⟨.coreConvert (.lam dom cod checked) eq (target formed),_,_,target formed⟩⟩

private def check (u limit steps depth rounds : Nat) : Nat → {n : Nat} →
    (Γ : Ctx n) → (t T : Tm n) → Nat → Answer u Γ t T
  | 0,_,_,_,_,_ => none
  | r+1,_,Γ,t,T,fuel => do
    let ⟨(k,l,left),formed⟩ ← inferSort u steps depth Γ T fuel
    match (dependent := true) t with
    | .lam D b =>
      match exposed : Head.run left T [] with
      | none => none
      | some (.pi A B,_) => checkLambda u steps depth rounds (@check u limit steps depth rounds r) Γ D b T A B formed exposed
      | some (_,more) => fallback u limit steps depth rounds Γ (.lam D b) T k l more
    | t => fallback u limit steps depth rounds Γ t T k l left

def checkClosed (limit steps depth rounds fuel : Nat) (w T : Tm 0) : Option Nat :=
  (check 0 limit steps depth rounds rounds .empty w T fuel).map Subtype.val

theorem check_closed_sound (ok : checkClosed limit steps depth rounds fuel w T = some last) :
    Checked 0 .empty w T ∧ Sorted 0 .empty T := by
  cases e : check 0 limit steps depth rounds rounds .empty w T fuel with
  | none => simp [checkClosed,e] at ok
  | some r => exact r.property .empty

def receive (limit steps depth rounds : Nat) (request attached witness : Tm 0) (fuel : Nat) : Option Nat := do
  if SpineInference.sameTerm request attached then
    checkClosed limit steps depth rounds fuel witness attached
  else none

theorem exact_closed_request (ok : receive limit steps depth rounds request attached witness fuel = some last) :
    request = attached ∧ Checked 0 .empty witness request ∧ Sorted 0 .empty request := by
  cases same : SpineInference.sameTerm request attached with
  | false => simp [receive,same] at ok
  | true =>
    obtain rfl := (SpineInference.term_equal _ _).mp same
    exact ⟨rfl,check_closed_sound (by simpa [receive,same] using ok)⟩

#print axioms check_closed_sound
#print axioms exact_closed_request
end Omega.FormationTyping.FunctionEtaCertificate
