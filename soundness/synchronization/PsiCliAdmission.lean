import PsiCliBuild
import PsiServiceAdmission

namespace Omega.Synchronization.Compiler.CliBuild

-- The largest literal service profile is the console selection. Prove
-- the gap for every actual admission, including smaller selections.
def unavailable : List Service :=
  reaches.filter fun s => decide (s.2 ∉ ServiceBuild.streams)

theorem insufficient {src build q offers table ms published installed live}
    (review : check src = true)
    (admit : ServiceAdmission.check build q offers table ms published installed live = true) :
    ∃ e, ServiceAdmission.Published build q ms e ∧
      unavailable.length = 9 ∧ ("process_authority","ProcessArguments") ∈ unavailable ∧
      ∀ s ∈ unavailable, s ∈ reaches ∧ s ∈ requests ∧ s.2 ∉ e.plan.services := by
  obtain ⟨_,_,_,_,_,_,subset,_⟩ := exact review
  obtain ⟨e,issued,_⟩ := ServiceAdmission.coverage admit
  refine ⟨e, issued, by decide, by decide, ?_⟩
  intro s missing
  obtain ⟨used,absent⟩ := List.mem_filter.mp missing
  refine ⟨used, subset _ used, ?_⟩
  have no := of_decide_eq_true absent
  obtain ⟨_,_,_,_,single | pair | triple⟩ := ServiceBuild.services_exact issued.1
  · rw [single]
    simp [ServiceBuild.streams] at no
    simpa using no.2.2
  · rw [pair.2]
    simp [ServiceBuild.streams] at no
    simpa [ServiceBuild.output] using And.intro no.2.1 no.2.2
  · rw [triple.2]
    exact no

#print axioms insufficient

end Omega.Synchronization.Compiler.CliBuild
