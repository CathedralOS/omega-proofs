import StrictProgram

namespace Omega.DriverFlow.StrictProgram

structure Recorded (p : Phases S H L) (start : S) (a b P : H) (l : L) (last : S) : Prop where
  events : ∃ I s₁ saved s₂ h₁ s₃ formed s₄ s₅ h₂,
    p.infer start P = some (I,s₁) ∧ p.normalize s₁ I = (s₂,some saved) ∧
    p.normalize s₂ saved = (s₃,some h₁) ∧ p.inspect s₃ h₁ = some formed ∧
    p.check s₃ a P formed = some s₄ ∧ p.check s₄ b P formed = some s₅ ∧
    p.normalize s₅ saved = (last,some h₂) ∧ p.inspect last h₂ = some (true,l)

theorem recorded (ok : strictRun p start a b P = some (l,last)) : Recorded p start a b P l last := by
  cases inf : p.infer start P with
  | none => simp [strictRun,prepare,inf] at ok
  | some pair =>
    obtain ⟨I,s₁⟩ := pair
    cases first : p.normalize s₁ I with | mk s₂ out =>
      cases out with
      | none => simp [strictRun,prepare,inf,first] at ok
      | some saved =>
        cases second : p.normalize s₂ saved with | mk s₃ head =>
          cases head with
          | none => simp [strictRun,prepare,inspectType,inf,first,second] at ok
          | some h₁ =>
            cases seen : p.inspect s₃ h₁ with
            | none => simp [strictRun,prepare,inspectType,inf,first,second,seen] at ok
            | some tag =>
              cases left : p.check s₃ a P tag with
              | none => simp [strictRun,prepare,inspectType,inf,first,second,seen,left] at ok
              | some s₄ =>
                cases right : p.check s₄ b P tag with
                | none => simp [strictRun,prepare,inspectType,inf,first,second,seen,left,right] at ok
                | some s₅ =>
                  cases again : p.normalize s₅ saved with | mk done finalHead =>
                    cases finalHead with
                    | none => simp [strictRun,prepare,inspectType,inf,first,second,seen,left,right,again] at ok
                    | some h₂ =>
                      cases finalSort : p.inspect done h₂ with
                      | none => simp [strictRun,prepare,inspectType,inf,first,second,seen,left,right,again,finalSort] at ok
                      | some pair =>
                        obtain ⟨k,j⟩ := pair
                        cases k <;> simp [strictRun,prepare,inspectType,inf,first,second,seen,left,right,again,finalSort] at ok
                        obtain ⟨rfl,rfl⟩ := ok
                        exact ⟨_,_,_,_,_,_,_,_,_,_,inf,first,second,seen,left,right,again,finalSort⟩

theorem public_strict (p : Phases S H L) (next : CompareProgram.Ops S H Unit R)
    (ok : strictRun p start a b P = some (l,last)) :
    publicRun p next start a b P = some (last,.ok (next.complete true)) := by
  obtain ⟨I,s₁,saved,s₂,h₁,s₃,formed,s₄,s₅,h₂,inf,first,second,seen,left,right,again,finalSort⟩ := (recorded ok).events
  have ready : prepare p start a b P = some (saved,s₅) := by simp [prepare,inspectType,inf,first,second,seen,left,right]
  have sort : (actions p next).sort s₅ P saved = (last,.ok true) := by simp [actions,inspectType,again,finalSort]
  simp [publicRun,ready,CompareProgram.strict (actions p next) s₅ a b P saved sort]
  rfl

#print axioms recorded
#print axioms public_strict
end Omega.DriverFlow.StrictProgram
