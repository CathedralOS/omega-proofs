import TraceReplay

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual

inductive Verdict (accept refuse : Nat → Prop) where
  | proved (left : Nat) (evidence : accept left)
  | unequal (left : Nat) (evidence : refuse left)
  | missingEvidence

-- The returned budget belongs to the execution that produced the answer.
-- A completed false comparison remains observable when callers have another
-- strategy available for unrepresented branches.
def judgeAt {Γ : Ctx n} (formed : Formed u Γ) (steps inferDepth depth : Nat) (a b T : Tm n) (fuel : Nat)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) :
    Verdict (fun left => run u steps inferDepth depth Γ a b T fuel = some (true,left) ∧ Same u Γ a b T)
            (fun left => run u steps inferDepth depth Γ a b T fuel = some (false,left)) :=
  match obs : observe formed steps inferDepth depth a b T fuel with
  | none => .missingEvidence
  | some (.inl left) => .unequal left (observed_false obs)
  | some (.inr (left,tr)) =>
    let evidence : Option (PLift (Same u Γ a b T)) := match tr.analyze.covered with
      | some proof => some ⟨tr.sound formed ta tb (proof.down formed)⟩
      | none => replayApplications formed steps inferDepth fuel tr ta tb
    match evidence with
    | none => .missingEvidence
    | some eq => .proved left ⟨(accepted_iff formed).mp ⟨tr,observed_accepted obs⟩,eq.down⟩

theorem judgeAt_unequal {Γ : Ctx n} (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (refusal : run u steps inferDepth depth Γ a b T fuel = some (false,left)) :
    judgeAt formed steps inferDepth depth a b T fuel ta tb = .unequal left refusal := by
  have obs := (declined_iff formed).mpr refusal
  unfold judgeAt
  split <;> simp_all

#print axioms judgeAt
#print axioms judgeAt_unequal
end Omega.FormationTyping.RecursiveDecision
