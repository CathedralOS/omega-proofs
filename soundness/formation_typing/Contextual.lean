import TypedEta

namespace Omega.FormationTyping.Contextual
open Omega.Dependent Declarative FunctionEta

inductive Claim (n : Nat) where
  | typing (value type : Tm n)
  | conversion (left right type : Tm n)

-- Typing and conversion can use each other's derivations. A converted
-- operand need not also have its new type in the beta-only calculus.
inductive Judgment (u : Nat) : {n : Nat} → Ctx n → Claim n → Prop where
  | base : Derives u Γ t T → Judgment u Γ (.typing t T)
  | coreConvert : Judgment u Γ (.typing t S) → Equal S T → Derives u Γ T (.univ k l) →
      Judgment u Γ (.typing t T)
  | convert : Judgment u Γ (.typing t S) → Judgment u Γ (.conversion S T (.univ k l)) →
      Derives u Γ T (.univ k l) → Judgment u Γ (.typing t T)
  | lam : Derives u Γ A (.univ kd i) → Derives u (.ext Γ A) B (.univ kc j) →
      Judgment u (.ext Γ A) (.typing b B) → Judgment u Γ (.typing (.lam A b) (.pi A B))
  -- Substituting a source operand may change its type through contextual
  -- conversion. Certify the resulting type in the same context.
  | applyValue : Judgment u Γ (.typing f (.pi A B)) → Judgment u Γ (.typing x A) →
      Derives u Γ (plug x B) (.univ k l) → Judgment u Γ (.typing (.app f x) (plug x B))
  | known : Converts u Γ a b T → Judgment u Γ (.conversion a b T)
  | betaEq : Judgment u Γ (.typing a T) → Judgment u Γ (.typing b T) →
      Omega.IndexTyping.ParamAgreement.Beta a b → Judgment u Γ (.conversion a b T)
  | etaEq : Judgment u Γ (.typing f (.pi A B)) → Derives u Γ (.pi A B) (.univ k l) →
      Judgment u Γ (.typing (.lam A (freshApp f)) (.pi A B)) →
      Judgment u Γ (.conversion f (.lam A (freshApp f)) (.pi A B))
  | lambdaEq : Derives u Γ A (.univ kd i) → Derives u (.ext Γ A) B (.univ kc j) →
      Judgment u (.ext Γ A) (.conversion b c B) →
      Judgment u Γ (.conversion (.lam A b) (.lam A c) (.pi A B))
  | strict : Derives u Γ P (.univ .strict l) → Judgment u Γ (.typing a P) →
      Judgment u Γ (.typing b P) → Judgment u Γ (.conversion a b P)
  | symm : Judgment u Γ (.conversion a b T) → Judgment u Γ (.conversion b a T)
  | trans : Judgment u Γ (.conversion a b T) → Judgment u Γ (.conversion b c T) → Judgment u Γ (.conversion a c T)
  | transportEq : Judgment u Γ (.conversion a b S) → Judgment u Γ (.conversion S T (.univ k l)) →
      Derives u Γ T (.univ k l) → Judgment u Γ (.conversion a b T)
  | app : Judgment u Γ (.conversion f g (.pi A B)) → Judgment u Γ (.conversion a b A) →
      Judgment u Γ (.typing (.app f a) (plug a B)) → Judgment u Γ (.typing (.app g b) (plug a B)) →
      Judgment u Γ (.conversion (.app f a) (.app g b) (plug a B))
  | atType : Judgment u Γ (.conversion a b S) → Equal S T → Derives u Γ T (.univ k l) →
      Judgment u Γ (.conversion a b T)

abbrev Has (u : Nat) (Γ : Ctx n) (t T : Tm n) := Judgment u Γ (.typing t T)
abbrev Same (u : Nat) (Γ : Ctx n) (a b T : Tm n) := Judgment u Γ (.conversion a b T)

private def Valid (u : Nat) (Γ : Ctx n) : Claim n → Prop
  | .typing _ T => Formed u Γ → Sorted u Γ T
  | .conversion a b T => Has u Γ a T ∧ Has u Γ b T

private theorem valid (d : Judgment u Γ claim) : Valid u Γ claim := by
  induction d with
  | base typed => exact fun ctx => regularity ctx typed
  | coreConvert _ _ t _ | convert _ _ t _ _ => exact fun _ => ⟨_,_,t⟩
  | lam a b _ _ => exact fun _ => ⟨_,_,.pi a b⟩
  | applyValue _ _ r _ _ => exact fun _ => ⟨_,_,r⟩
  | betaEq a b _ _ _ | etaEq a _ b _ _ => exact ⟨a,b⟩
  | known eq => exact ⟨.base eq.typed.1,.base eq.typed.2⟩
  | lambdaEq dom cod _ ih => exact ⟨.lam dom cod ih.1,.lam dom cod ih.2⟩
  | strict _ a b _ _ => exact ⟨a,b⟩
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact ⟨l.1,r.2⟩
  | transportEq _ e target ih _ => exact ⟨.convert ih.1 e target,.convert ih.2 e target⟩
  | app _ _ a b _ _ _ _ => exact ⟨a,b⟩
  | atType _ eq sorted ih => exact ⟨.coreConvert ih.1 eq sorted,.coreConvert ih.2 eq sorted⟩

theorem same_typed (eq : Same u Γ a b T) : Has u Γ a T ∧ Has u Γ b T := valid eq
theorem has_sorted (ctx : Formed u Γ) (t : Has u Γ a T) : Sorted u Γ T := valid t ctx

#print axioms same_typed
#print axioms has_sorted
end Omega.FormationTyping.Contextual
