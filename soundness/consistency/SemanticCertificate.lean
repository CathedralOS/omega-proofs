import SemanticComparison
import Consistency

namespace Omega.Consistency.SemanticCertificate
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping Declarative SemanticTyping

-- Both compared types must inhabit the same checked universe. A successful
-- raw comparison suffices even if the syntactic evidence recognizer stops.
def compareTypes {Γ : Ctx n} (formed : Formed u Γ) (steps depth limit rounds : Nat) (actual T : Tm n)
    (target : Derives u Γ T (.univ k l)) (fuel : Nat) : Option {_left : Nat // Change Γ actual T} := do
  match guard : Certificate.checkType u steps depth rounds Γ actual (.univ k l) fuel with
  | none => none
  | some valid =>
    match result : RecursiveDecision.run u steps depth limit Γ actual T (.univ k l) valid with
    | some (true,left) =>
      have actualSort := (Certificate.check_sound u _ _ _ _ _ _ _ _ formed guard).1
      have same := SemanticComparison.run_checked formed (.of_ordinary actualSort) (.of_ordinary target) result
      return ⟨left,fun ρ {_ _} e => by
        obtain ⟨r,code⟩ := at_universe.mp (same.value ρ e.left)
        exact .inr ⟨_,_,r,code⟩⟩
    | _ => none

private def rules (u steps depth limit rounds : Nat) : FunctionEtaCertificate.Rules u where
  witness := Typed u
  conversion := fun Γ a b _ _ => Change Γ a b
  compare := fun ctx actual T _ _ sorted => compareTypes ctx steps depth limit rounds actual T sorted
  applyConversion := fun inferred eq _ => .convert (.of_ordinary inferred) eq
  applyLambda := fun dom cod body eq _ => .convert (.lam (.of_ordinary dom) (.of_ordinary cod) body) (.core eq)

def checkClosed (steps depth limit rounds fuel : Nat) (w T : Tm 0) : Option Nat :=
  FunctionEtaCertificate.checkClosedUsing (rules 0 steps depth limit rounds) steps depth rounds fuel w T

theorem checked_witness (ok : checkClosed steps depth limit rounds fuel w T = some last) :
    Typed 0 .empty w T ∧ Sorted 0 .empty T :=
  FunctionEtaCertificate.checkClosedUsing_sound (rules 0 steps depth limit rounds) ok

theorem refuses_bottom : checkClosed steps depth limit rounds fuel witness (Bottom l) = none := by
  cases h : checkClosed steps depth limit rounds fuel witness (Bottom l) with
  | none => rfl
  | some last =>
    let ρ : Nat → Nat := fun _ => 0
    let e : VEnv 0 := Fin.elim0
    have typed := (checked_witness h).1
    have fn := typed.interpret ρ (Envs.empty (σ := e) (τ := e))
    exact False.elim (empty_elimination (apply_at fn (empty_element ρ l)))

-- Two proof arguments of a strict proposition may index the same family.
-- The closed identity on F p checks at F q exactly when the indices are
-- proofs. Changing only the universe kind makes the same receiver refuse.
private def family (bind : {n : Nat} → Tm n → Tm (n+1) → Tm n) (k : Omega.Dependent.Kind) (body : Tm 5) : Tm 0 :=
  bind (.univ k (.lit 0)) (bind (.var 0) (bind (.var 1)
    (bind (.pi (.var 2) (.univ .relevant (.lit 0))) (bind (.app (.var 0) (.var 2)) body))))

private def familyCheck (k : Omega.Dependent.Kind) : Option Nat :=
  checkClosed 24 24 24 24 64 (family (@Tm.lam) k (.var 0))
    (family (@Tm.pi) k (.app (.var 1) (.var 2)))

#eval show IO Unit from do
  unless familyCheck .strict == some 64 && familyCheck .relevant == none do
    throw (IO.userError "The strict-index certificate must pass with budget 64 and its relevant twin must fail.")

#print axioms checked_witness
#print axioms refuses_bottom
end Omega.Consistency.SemanticCertificate
