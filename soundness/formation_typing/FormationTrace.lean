import FormationInfer

namespace Omega.FormationTyping
open Omega.Dependent Omega.IndexTyping Omega.FormationLevels

-- A successful trace records the inferred type supplied to each normalization.
-- Fuel left by the first normalization is the input to the body inference.
inductive Inferred (ops : Other) (u : Nat) :
    {n : Nat} → Ctx n → Tm n → Nat → Tm n → Nat → Prop where
  | var : Inferred ops u Γ (.var i) fuel (Γ.get i) fuel
  | sort : l.Scoped u → successor l = some s → Inferred ops u Γ (.univ k l) fuel (.univ .relevant s) fuel
  | pi : Inferred ops u Γ A fuel D r₁ → Head.run r₁ D [] = some (.univ kd d,r₂) →
      Inferred ops u (.ext Γ A) B r₂ C r₃ → Head.run r₃ C [] = some (.univ kc c,left) →
      Inferred ops u Γ (.pi A B) fuel (.univ kc (maximum d c)) left
  | lam : Inferred ops u Γ A fuel D r₁ → Head.run r₁ D [] = some (.univ kd d,r₂) →
      Inferred ops u (.ext Γ A) b r₂ B left → Inferred ops u Γ (.lam A b) fuel (.pi A B) left
  | app : ops.infer Γ (.app f a) fuel = some (T,left) → Inferred ops u Γ (.app f a) fuel T left

theorem sort_observation {result : Result n} (ok : asSort result = some (k,l,last)) :
    ∃ T left, result = some (T,left) ∧ Head.run left T [] = some (.univ k l,last) := by
  cases result with
  | none => contradiction
  | some p =>
    obtain ⟨T,left⟩ := p
    cases h : Head.run left T [] with
    | none => simp [asSort,h] at ok
    | some p =>
      obtain ⟨head,more⟩ := p
      cases head with
      | univ q v =>
        simp [asSort,h] at ok
        obtain ⟨rfl,rfl,rfl⟩ := ok
        exact ⟨T,left,rfl,h⟩
      | var | pi | lam | app => simp [asSort,h] at ok

theorem infer_trace (t : Tm n) (Γ : Ctx n) (ok : infer ops u Γ t fuel = some (T,left)) :
    Inferred ops u Γ t fuel T left := by
  induction t generalizing fuel left with
  | var => cases ok; exact .var
  | univ k l =>
    cases sc : inScope u l with
    | false => simp [infer,sc] at ok
    | true =>
      cases su : successor l with
      | none => simp [infer,sc,su] at ok
      | some s =>
        simp [infer,sc,su] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .sort ((scope_check l).mp sc) su
  | lam A b ia ib =>
    cases a : asSort (infer ops u Γ A fuel) with
    | none => simp [infer,a] at ok
    | some p =>
      obtain ⟨kd,d,afterDomain⟩ := p
      cases body : infer ops u (.ext Γ A) b afterDomain with
      | none => simp [infer,a,body] at ok
      | some p =>
        obtain ⟨B,last⟩ := p
        simp [infer,a,body] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨_,_,ad,da⟩ := sort_observation a
        exact .lam (ia _ ad) da (ib _ body)
  | app => exact .app ok
  | pi A B ia ib =>
    cases a : asSort (infer ops u Γ A fuel) with
    | none => simp [infer,a] at ok
    | some p =>
      obtain ⟨kd,d,afterDomain⟩ := p
      cases b : asSort (infer ops u (.ext Γ A) B afterDomain) with
      | none => simp [infer,a,b] at ok
      | some p =>
        obtain ⟨kc,c,rest⟩ := p
        simp [infer,a,b] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨_,_,ad,da⟩ := sort_observation a
        obtain ⟨_,_,bc,cb⟩ := sort_observation b
        exact .pi (ia _ ad) da (ib _ bc) cb

#print axioms sort_observation
#print axioms infer_trace
end Omega.FormationTyping
