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
    else if shape : tr.spineTelescope.isSome then
      some ⟨tr.spine_sound formed ta tb (Option.some_get shape).symm⟩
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

private theorem proved_from_trace (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (covered : (run_trace formed ok).direct = true ∨ (run_trace formed ok).spineTelescope.isSome)
    (equal : Same u Γ a b T) :
    judgeAt formed steps inferDepth depth a b T fuel ta tb =
      .proved left ⟨ok,equal⟩ := by
  have selected := accepted_generated formed ok
  unfold judgeAt
  split
  · rename_i obs; simp [acceptedTrace,obs] at selected
  · rename_i _ obs; simp [acceptedTrace,obs] at selected
  · rename_i result tr obs
    have pair : result = left ∧ tr = run_trace formed ok := by
      simpa [acceptedTrace,obs] using selected
    obtain ⟨rfl,rfl⟩ := pair
    obtain direct | spine := covered
    · simp [direct]
    · by_cases direct : (run_trace formed ok).direct = true <;> simp [direct,spine]

theorem judgeAt_proved_through_two (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) (limit : depth ≤ 2) :
    judgeAt formed steps inferDepth depth a b T fuel ta tb =
      .proved left ⟨ok,run_sound_through_two formed ta tb ok limit⟩ := by
  have h := run_height formed ok
  exact proved_from_trace formed ta tb ok (.inl ((run_trace formed ok).direct_through_one (by omega)))
    (run_sound_through_two formed ta tb ok limit)

theorem judgeAt_proved_on_spine (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (shape : (run_trace formed ok).spineTelescope = some tip) :
    judgeAt formed steps inferDepth depth a b T fuel ta tb =
      .proved left ⟨ok,(run_trace formed ok).spine_sound formed ta tb shape⟩ :=
  proved_from_trace formed ta tb ok (.inr (by simp [shape])) ((run_trace formed ok).spine_sound formed ta tb shape)

-- The source projection completed the comparison in the right-hand
-- context. Its entire equality can be used after changing the binder,
-- including when the two domains are equal only by strict proof irrelevance.
theorem completed_spine_under_binder {Γ : Ctx n} (formed : Formed u (.ext Γ R))
    (ta : Derives u (.ext Γ R) a T) (tb : Derives u (.ext Γ R) b T)
    (ok : run u steps inferDepth depth (.ext Γ R) a b T fuel = some (true,left))
    (shape : (run_trace formed ok).spineTelescope = some tip)
    (domains : DependentRules.Derivation u Γ (.conversion L R (.univ k l))) :
    DependentRules.Derivation u (.ext Γ L) (.conversion a b T) :=
  DependentRules.under_converted_domain domains (DependentRules.typed_sides domains).2
    (DependentRules.of_contextual ((run_trace formed ok).spine_sound formed ta tb shape))

#print axioms judgeAt
#print axioms judgeAt_unequal
#print axioms judgeAt_proved_through_two
#print axioms judgeAt_proved_on_spine
#print axioms completed_spine_under_binder
end Omega.FormationTyping.RecursiveDecision
