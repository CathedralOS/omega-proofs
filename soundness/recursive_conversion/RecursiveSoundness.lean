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
    let evidence : Option (PLift (Same u Γ a b T)) := if direct : tr.direct then
      some ⟨tr.direct_sound direct formed ta tb⟩
    else match tr.analyze.covered with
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

theorem judgeAt_proved_through_two (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) (limit : depth ≤ 2) :
    judgeAt formed steps inferDepth depth a b T fuel ta tb =
      .proved left ⟨ok,run_sound_through_two formed ta tb ok limit⟩ := by
  have selected := accepted_generated formed ok
  have h := run_height formed ok
  have direct := (run_trace formed ok).direct_through_one (by omega)
  unfold judgeAt
  split
  · rename_i obs; simp [acceptedTrace,obs] at selected
  · rename_i _ obs; simp [acceptedTrace,obs] at selected
  · rename_i result tr obs
    have pair : result = left ∧ tr = run_trace formed ok := by
      simpa [acceptedTrace,obs] using selected
    obtain ⟨rfl,rfl⟩ := pair
    simp [direct]

#print axioms judgeAt
#print axioms judgeAt_unequal
#print axioms judgeAt_proved_through_two
end Omega.FormationTyping.RecursiveDecision
