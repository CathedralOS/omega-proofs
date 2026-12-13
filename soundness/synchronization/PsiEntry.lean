import PsiClosure

namespace Omega.Synchronization.Psi.V3

def format? : String → Option Format
  | "v1" => some .compact
  | "v2" => some .nested
  | "saved" => some .saved
  | _ => none

def policy? : String → Option Bool
  | "deliver" => some true
  | "skip" => some false
  | _ => none

-- The only externally selectable operations. Publishing evidence is
-- separate from a run and cannot return a completed snapshot.
inductive Response where
  | issued (certificate : Bytes)
  | completed (state : Snapshot)

def request (mode format : String) (generation source image input : ByteArray) :
    Option Response := do
  let f ← format? format
  let payload : Payload := ⟨f, generation, source, image⟩
  if mode = "issue" then
    return .issued (← issue payload input.data.toList)
  let d ← policy? mode
  return .completed (← run ⟨payload, some input.data.toList⟩ d)

theorem request_exact {mode format : String} {generation source image input : ByteArray}
    {s : Snapshot} (completed : request mode format generation source image input =
      some (.completed s)) :
    ∃ f d, format? format = some f ∧ policy? mode = some d ∧
      let p : ProductionArtifact := ⟨⟨f, generation, source, image⟩, some input.data.toList⟩
      productionAdmitted p ∧ ProductionReachable .arbitrary p s ∧
      ¬ InternalDeadlock s ∧ (∀ i, Nested.finished (s.workers i) = true) := by
  obtain ⟨f, fmt, h⟩ := Option.bind_eq_some_iff.mp completed
  dsimp only at h
  split at h
  · obtain ⟨_, _, impossible⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj impossible
  · obtain ⟨d, policy, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨result, ran, same⟩ := Option.bind_eq_some_iff.mp rest
    cases Response.completed.inj (Option.some.inj same)
    obtain ⟨ok, path, finished⟩ := run_safe ran
    exact ⟨f, d, fmt, policy, ok, path, (production_safe path).1, finished⟩

#print axioms request_exact
end Omega.Synchronization.Psi.V3
