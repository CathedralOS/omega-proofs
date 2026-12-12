import PsiNestedSafety

namespace Omega.Synchronization.Psi.Nested

-- The same admitted program takes either arm depending on which worker
-- advances first. This keeps the failure branch exercise independent of
-- the deterministic driver's first-enabled scheduling choice.
private def race : Program 2 := fun i =>
  if i = 0 then .attempt 1 (.release 1 .ret) .ret else .acquire 1 (.release 1 .ret)

private def contender : Thread := ⟨[1], [], .release 1 .ret, []⟩

theorem both_outcomes :
    check (fun _ => 0) race = true ∧
    (∃ s, Reaches race s ∧ next? s 0 false = some contender) ∧
    (∃ s, Reaches race s ∧ next? s 0 false = some ⟨[], [], .ret, []⟩) := by
  refine ⟨by decide, ⟨initial race, .start, ?_⟩, ⟨update (initial race) 1 contender, ?_, ?_⟩⟩
  · rfl
  · exact .step (i := 1) (deliver := false) .start rfl
  · rfl

#print axioms both_outcomes
end Omega.Synchronization.Psi.Nested
