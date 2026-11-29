import ContextualGrants
import NestedArena

namespace Omega.Strengthening.GlobalTerms
open Omega FormationTyping Declarative ArenaGrants

-- The compiled receiver consumes these same six rows. Definition 4 contains
-- an application under a lambda, and its requested result is the family F a.
theorem nested_contextual :
    Authorized 0 6 0 Example.signature .empty Example.witness Example.expected [0,1,2,3] := by
  obtain ⟨_,walk,allowed⟩ := Example.run_checked
  exact completed_grants (handles:=[]) Example.bounded Example.formed .empty Example.typed
    Example.goal_formed Example.physical .nil (.app rfl (.const rfl) (.const rfl))
    (.app rfl (.const rfl) (.const rfl)) walk allowed 0

-- The ordinary comparison can erase an ill-typed argument under beta.
-- A caller still needs an independently formed expected type.
private def wrong : Tm 0 := .app (.univ 0) (.univ 0)
private def badGoal : Tm 0 := .app (.lam (.univ 2) (.univ 1)) wrong

theorem unchecked_goal_converts (s : Sig) : Checks s .empty (.univ 0) badGoal :=
  ⟨_,.sort,_,.refl,.cons .beta .refl⟩

private theorem appArg {Γ : Dependent.Ctx n} {t T : Dependent.Tm n}
    (typed : Derives u Γ t T) : ∀ f a, t = .app f a →
      (∃ B, Derives u Γ a B) ∧ (∃ A B, Derives u Γ f (.pi A B)) := by
  induction typed with
  | app f a _ _ => rintro _ _ eq; cases eq; exact ⟨⟨_,a⟩,⟨_,_,f⟩⟩
  | convert _ _ _ ih _ => exact ih
  | var | sort | pi | lam => rintro _ _ eq; cases eq

theorem malformed_goal (g : Values m) (Δ : Dependent.Ctx m) (u : Nat) :
    ¬ Sorted u Δ (closed g badGoal) := by
  rintro ⟨_,_,ty⟩
  obtain ⟨⟨_,bad⟩,_⟩ := appArg ty _ _ rfl
  obtain ⟨_,_,_,fn⟩ := appArg bad _ _ rfl
  have canonical : Derives u Δ (.univ .relevant (.lit 0)) (.univ .relevant (.next (.lit 0))) := .sort trivial
  exact PiEquality.universe_not_product (type_unique canonical fn)

-- This well-formed request mentions the only opaque ordinal solely in its
-- expected type. Beta reduction then erases that argument.
private def oneType : Sig
  | 0 => some ⟨.univ 0,none⟩
  | _ + 1 => none
private def expectedOnly : Tm 0 := .app (.lam (.univ 0) (.univ 1)) (.const 0)

theorem goal_only_grant : Authorized 0 1 2 oneType .empty (.univ 0) expectedOnly [0] := by
  apply authorized_judgment
  · intro i d hit; cases i <;> simp_all [oneType]
  · intro i d hit
    cases i with
    | zero =>
      simp only [oneType,Option.some.injEq] at hit; subst d
      exact ⟨⟨1,_,.sort,_,.refl,.refl⟩,by simp⟩
    | succ _ => simp [oneType] at hit
  · exact .empty
  · exact ⟨_,.sort,_,.refl,.cons .beta .refl⟩
  · exact ⟨_,.app (.lam .sort .refl .sort) .refl (.const (D:=⟨.univ 0,none⟩) rfl) ⟨_,.refl,.refl⟩,_,.refl,.refl⟩
  · intro i d _ hit _; cases i <;> simp_all [oneType]

theorem missing_goal_grant : ¬ Authorized 0 1 2 oneType .empty (.univ 0) expectedOnly [] := by
  rintro ⟨w,_,_,_,_,allowed,_⟩
  have used : Needed oneType .empty (.univ 0) expectedOnly 0 :=
    .root (by simp [roots,ctxRefs,refs,expectedOnly])
  have hit : restrict oneType (Needed oneType .empty (.univ 0) expectedOnly) 0 = some ⟨.univ 0,none⟩ := by
    classical simp [restrict,used,oneType]
  obtain ⟨j,_⟩ := w.hasBinder 0 _ (by decide) hit rfl
  exact List.not_mem_nil (allowed j)

#print axioms nested_contextual
#print axioms unchecked_goal_converts
#print axioms malformed_goal
#print axioms goal_only_grant
#print axioms missing_goal_grant
end Omega.Strengthening.GlobalTerms
