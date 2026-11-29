import CheckFormed

namespace Omega.DriverFlow.CheckFormed

theorem forms_goal {ops : Ops S H L}
    (done : run ops n ctx w goal s = some (result,last)) :
    ∃ inferred s₁ sort s₂, ops.infer s ctx goal = some (inferred,s₁) ∧
      ops.sort s₁ ctx goal inferred = some (sort,s₂) := by
  cases n with
  | zero => simp [run] at done
  | succ n =>
    obtain ⟨⟨i,s₁⟩,hi,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨⟨l,s₂⟩,hl,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨i,s₁,l,s₂,hi,hl⟩

private theorem step_restores {ops : Ops S H L}
    {child : List H → H → H → S → Option (Outcome H × S)}
    (restores : ∀ {xs a b s ys last}, child xs a b s = some (.checked ys,last) → ys = xs)
    (done : step ops child ctx w goal s = some (.checked ys,last)) : ys = ctx := by
  unfold step at done
  simp only [bind, Option.bind] at done
  repeat' first | contradiction | (split at done <;> try dsimp only at done)
  all_goals first | contradiction | simp_all only [Option.some.injEq, Prod.mk.injEq, Outcome.checked.injEq, reduceCtorEq, List.take_length]
  all_goals grind [List.take_length]

theorem restores_scope {ops : Ops S H L}
    (done : run ops n ctx w goal s = some (.checked ys,last)) : ys = ctx := by
  induction n generalizing ctx w goal s ys last with
  | zero => simp [run] at done
  | succ n ih => exact step_restores (fun h => ih h) done

#print axioms forms_goal
#print axioms restores_scope

end Omega.DriverFlow.CheckFormed
