import ApplicationMiss

namespace Omega.DriverFlow.ApplicationMiss

theorem returned {ops : Operations S H} (ok : run ops start f a = some (.returned k,last)) :
    ∃ F s₁ head s₂ D B X s₃ I s₄ level s₅ carrier s₆ s₇,
      ops.infer start f = some (F,s₁) ∧ ops.head s₁ F = some (head,s₂) ∧
      ops.product head = some (some (D,B)) ∧ ops.pair a = some false ∧
      ops.infer s₂ a = some (X,s₃) ∧ ops.infer s₃ D = some (I,s₄) ∧
      ops.sort s₄ D I = some (level,s₅) ∧ ops.insert s₅ level = some (carrier,s₆) ∧
      ops.compare s₆ X D carrier = some (true,s₇) ∧ ops.replace s₇ B a = some (k,last) := by
  obtain ⟨⟨F,s₁⟩,fn,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨h,s₂⟩,expose,next⟩ := Option.bind_eq_some_iff.mp next
  cases pi : ops.product h with
  | none => simp [pi] at next
  | some row =>
    cases row with
    | none => simp [pi] at next
    | some pair =>
      obtain ⟨D,B⟩ := pair
      cases p : ops.pair a with
      | none => simp [pi,p] at next
      | some isPair =>
        cases isPair with
        | true => simp [pi,p] at next
        | false =>
          simp only [pi,p] at next
          obtain ⟨⟨X,s₃⟩,arg,next⟩ := Option.bind_eq_some_iff.mp next
          obtain ⟨⟨I,s₄⟩,dom,next⟩ := Option.bind_eq_some_iff.mp next
          obtain ⟨⟨l,s₅⟩,sort,next⟩ := Option.bind_eq_some_iff.mp next
          obtain ⟨⟨c,s₆⟩,ins,next⟩ := Option.bind_eq_some_iff.mp next
          obtain ⟨⟨yes,s₇⟩,cmp,next⟩ := Option.bind_eq_some_iff.mp next
          cases yes with
          | false => simp at next
          | true =>
            obtain ⟨⟨_,_⟩,sub,eq⟩ := Option.bind_eq_some_iff.mp next
            obtain ⟨rfl,rfl⟩ : _ ∧ _ := by simpa only [Option.some.injEq,Prod.mk.injEq,Outcome.returned.injEq] using eq
            exact ⟨F,s₁,h,s₂,D,B,X,s₃,I,s₄,l,s₅,c,s₆,s₇,fn,expose,pi,rfl,arg,dom,sort,ins,cmp,sub⟩

theorem not_function {ops : Operations S H}
    (child : ops.infer start f = some (F,s₁)) (head : ops.head s₁ F = some (h,s₂))
    (row : ops.product h = some none) :
    run ops start f a = some (.notFunction f h,s₂) := by simp [run,child,head,row]

#print axioms returned
#print axioms not_function
end Omega.DriverFlow.ApplicationMiss
