import CompareProgram

namespace Omega.DriverFlow.CompareProgram

variable {S H E R : Type} (ops : Ops S H E R) (initial : S) (left right shared inferred : H)

theorem normalized {start : S} (sorted : ops.sort initial shared inferred = (start, .ok false))
    (different : ops.equal start left right = false) :
    run ops initial left right shared inferred =
      let (s₁, l) := ops.head start left
      match l with
      | .error e => (s₁, .error e)
      | .ok lh =>
        let (s₂, r) := ops.head s₁ right
        match r with
        | .error e => (s₂, .error e)
        | .ok rh =>
          if ops.equal s₂ lh rh then (s₂, .ok (ops.complete true))
          else ops.enter s₂ lh rh shared := by
  generalize first : ops.head start left = p
  obtain ⟨s₁, l⟩ := p
  cases l with
  | error e => simp [run, sorted, different, first]
  | ok lh =>
    generalize second : ops.head s₁ right = p
    obtain ⟨s₂, r⟩ := p
    cases r <;> simp [run, sorted, different, first, second]

theorem strict {s : S} (sorted : ops.sort initial shared inferred = (s, .ok true)) :
    run ops initial left right shared inferred = (s, .ok (ops.complete true)) := by
  simp only [run, sorted]

theorem original {s : S} (sorted : ops.sort initial shared inferred = (s, .ok false))
    (same : ops.equal s left right = true) :
    run ops initial left right shared inferred = (s, .ok (ops.complete true)) := by
  simp only [run, sorted, same, ↓reduceIte]

theorem sort_error {s : S} {e : E} (failed : ops.sort initial shared inferred = (s, .error e)) :
    run ops initial left right shared inferred = (s, .error e) := by
  simp only [run, failed]

#print axioms normalized
#print axioms strict
#print axioms original
#print axioms sort_error

end Omega.DriverFlow.CompareProgram
