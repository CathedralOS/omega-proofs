import SubjectReduction

namespace Omega.FormationTyping.Declarative
open Omega.Dependent Omega.FormationLevels

private def Origin (u : Nat) (Γ : Ctx n) (t T : Tm n) : Prop :=
  match t with
  | .var i => Equal (Γ.get i) T
  | .univ _ l => Equal (.univ .relevant (.next l)) T
  | .pi A B => ∃ kd i kc j, Derives u Γ A (.univ kd i) ∧ Derives u (.ext Γ A) B (.univ kc j) ∧
      Equal (.univ kc (.join i j)) T
  | .lam A b => ∃ B, Derives u (.ext Γ A) b B ∧ Equal (.pi A B) T
  | .app f a => ∃ A B, Derives u Γ f (.pi A B) ∧ Derives u Γ a A ∧ Equal (plug a B) T

private theorem origin (typed : Derives u Γ t T) : Origin u Γ t T := by
  induction typed with
  | var | sort => exact .beta .refl
  | pi d c _ _ => exact ⟨_,_,_,_,d,c,.beta .refl⟩
  | lam _ _ b _ _ _ => exact ⟨_,b,.beta .refl⟩
  | app f a _ _ => exact ⟨_,_,f,a,.beta .refl⟩
  | @convert _ Γ t _ _ _ _ _ eq _ old _ =>
    cases t with
    | var | univ => exact old.trans eq
    | pi =>
      obtain ⟨_,_,_,_,d,c,e⟩ := old
      exact ⟨_,_,_,_,d,c,e.trans eq⟩
    | lam =>
      obtain ⟨_,b,e⟩ := old
      exact ⟨_,b,e.trans eq⟩
    | app =>
      obtain ⟨_,_,f,a,e⟩ := old
      exact ⟨_,_,f,a,e.trans eq⟩

theorem application_origin (app : Derives u Γ (.app f a) T) :
    ∃ A B, Derives u Γ f (.pi A B) ∧ Derives u Γ a A ∧ Equal (plug a B) T := origin app

theorem app_function_typable (app : Derives u Γ (.app f a) T) : ∃ G, Derives u Γ f G := by
  obtain ⟨_,_,fn,_,_⟩ := origin app
  exact ⟨_,fn⟩

-- Conversion may occur after any introduction or elimination. The type is
-- unique up to compatible beta conversion and semantic universe equality.
theorem type_unique (left : Derives u Γ t T) (right : Derives u Γ t S) : Equal T S := by
  induction left with
  | var | sort => exact origin right
  | pi _ _ dom cod =>
    obtain ⟨_,_,_,_,d,c,e⟩ := origin right
    obtain ⟨_,fd⟩ := PiEquality.univ_injective (dom d)
    obtain ⟨rfl,fc⟩ := PiEquality.univ_injective (cod c)
    refine Equal.trans (.level (fun ρ => ?_)) e
    change max (denote ρ _) (denote ρ _) = max (denote ρ _) (denote ρ _)
    rw [fd ρ,fc ρ]
  | lam _ _ _ _ _ body =>
    obtain ⟨_,b,e⟩ := origin right
    exact (Equal.pi (.beta .refl) (body b)).trans e
  | app _ _ fn _ =>
    obtain ⟨_,_,f,_,e⟩ := origin right
    exact ((PiEquality.pi_injective (fn f)).2.subst (one _)).trans e
  | convert _ eq _ term _ => exact eq.symm.trans (term right)

-- When an application has already been checked, recover the operand at the
-- domain exposed by a separately inferred type of the same function.
theorem application_parts (formed : Formed u Γ) (typed : Derives u Γ (.app f a) T)
    (fn : Derives u Γ f (.pi A B)) : Derives u Γ a A ∧ Equal (plug a B) T := by
  obtain ⟨_,_,old,arg,result⟩ := origin typed
  obtain ⟨domain,codomain⟩ := PiEquality.pi_injective (type_unique old fn)
  obtain ⟨_,_,piSort⟩ := regularity formed fn
  obtain ⟨_,_,dom⟩ := (pi_parts piSort).1
  exact ⟨.convert arg domain dom,(codomain.symm.subst (one a)).trans result⟩

#print axioms type_unique
#print axioms application_parts
end Omega.FormationTyping.Declarative
