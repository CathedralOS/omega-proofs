import PiProgram

namespace Omega.DriverFlow.PiProgram

structure Calls (S H L : Type) where
  infer : S → List H → H → H → S → Prop
  sort : S → List H → H → H → Option L → S → Prop
  insert : S → L → H → S → Prop

abbrev Child (S H : Type) := S → List H → H → H → H → Bool → S → Prop

def Returns (p : Calls S H L) (child : Child S H) : Script H L → S → Bool → S → Prop
  | .done v, i, answer, o => v = answer ∧ i = o
  | .failed, _, _, _ => False
  | .infer ctx h k, i, answer, o => ∃ v s, p.infer i ctx h v s ∧ Returns p child (k v) s answer o
  | .sort ctx h v onError k, i, answer, o =>
    (∃ s, p.sort i ctx h v none s ∧ Returns p child onError s answer o) ∨
    (∃ t s, p.sort i ctx h v (some t) s ∧ Returns p child (k t) s answer o)
  | .insert t k, i, answer, o => ∃ v s, p.insert i t v s ∧ Returns p child (k v) s answer o
  | .compare ctx l r t no yes, i, answer, o =>
    (∃ s, child i ctx l r t false s ∧ Returns p child no s answer o) ∨
    (∃ s, child i ctx l r t true s ∧ Returns p child yes s answer o)

theorem accepted (p : Calls S H L) (child : Child S H) :
    Returns p child (run ctx ld lc rd rc) i true o ↔
    ∃ di s₁, p.infer i ctx ld di s₁ ∧ ∃ d s₂, p.sort s₁ ctx ld di (some d) s₂ ∧
    ∃ dt s₃, p.insert s₂ d dt s₃ ∧ ∃ s₄, child s₃ ctx ld rd dt true s₄ ∧
    ∃ bi s₅, p.infer s₄ (ctx ++ [ld]) lc bi s₅ ∧
    ∃ b s₆, p.sort s₅ (ctx ++ [ld]) lc bi (some b) s₆ ∧
    ∃ bt s₇, p.insert s₆ b bt s₇ ∧ child s₇ (ctx ++ [ld]) lc rc bt true o := by
  simp [run, Returns]

#print axioms accepted
end Omega.DriverFlow.PiProgram
