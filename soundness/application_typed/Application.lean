import Plug

namespace Omega.ApplicationTyped
open Omega.Dependent
open Omega.Remap (erase)
open Omega.TermSubstitution (Tree encode replace encoded_plug)

-- Every link records the typing witnesses for a genuine type-level beta
-- redex. The head and ordinary comparison may take several such steps.
inductive TypePath (u : Nat) (Γ : Ctx n) : Tm n → Tm n → Prop where
  | same : TypePath u Γ x x
  | down : HasType u Γ D (.univ kd i) → HasType u (.ext Γ D) C (.univ kc j) →
      HasType u Γ x D → TypePath u Γ (plug x C) target →
      TypePath u Γ (.app (.lam D C) x) target
  | up : HasType u Γ D (.univ kd i) → HasType u (.ext Γ D) C (.univ kc j) →
      HasType u Γ x D → TypePath u Γ (.app (.lam D C) x) target →
      TypePath u Γ (plug x C) target

theorem transport (path : TypePath u Γ A B) (h : HasType u Γ t A) : HasType u Γ t B := by
  induction path with
  | same => exact h
  | down d c a _ ih => exact ih (.convDown d c a h)
  | up d c a _ ih => exact ih (.convUp d c a h)

def Returns (p : Kind → Level → Nat) (u : Nat) (Γ : Ctx n) (t : Tm n) (out : Tree) : Prop :=
  ∃ T, HasType u Γ t T ∧ encode p (erase T) = out

theorem checked_argument (p) (fn : HasType u Γ f F) (head : TypePath u Γ F (.pi A B))
    (arg : HasType u Γ a A)
    (result : out = replace (encode p (erase B)) 0 (encode p (erase a))) :
    HasType u Γ (.app f a) (plug a B) ∧ Returns p u Γ (.app f a) out := by
  have app := HasType.app (transport head fn) arg
  exact ⟨app,plug a B,app,(encoded_plug p a B).trans result.symm⟩

theorem inferred_argument (p) (fn : HasType u Γ f F) (head : TypePath u Γ F (.pi A B))
    (arg : HasType u Γ a C) (comparison : TypePath u Γ C A)
    (result : out = replace (encode p (erase B)) 0 (encode p (erase a))) :
    HasType u Γ (.app f a) (plug a B) ∧ Returns p u Γ (.app f a) out :=
  checked_argument p fn head (transport comparison arg) result

#print axioms transport
#print axioms checked_argument
#print axioms inferred_argument
end Omega.ApplicationTyped
