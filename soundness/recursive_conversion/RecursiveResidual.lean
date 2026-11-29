import RecursiveSoundness
import DependentRegularity
import SubstitutionExposure

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual

-- At an application, the two finished child comparisons use types chosen
-- from the *left* function. The ordinary typings of the complete applications
-- need not give these types to the right function and right argument.
def Trace.heterogeneousChildren : Trace u Γ a b T → Prop
  | .strict _ | .identical _ | .variable _ => True
  | .heads _ _ c | .bothLambda _ _ c | .etaLeft _ _ c | .etaRight _ _ c => c.heterogeneousChildren
  | @Trace.application _ _ _ f F _ _ A _ x y g T n e args fns =>
    args.heterogeneousChildren ∧ fns.heterogeneousChildren ∧
      ((Trace.application (T := T) n e args fns).composed = false → fns.usesTypedEquality →
        ∀ formed : Formed u Γ, (Trace.application (T := T) n e args fns).exposesPi formed = false →
        Derives u Γ (.app f x) T → Derives u Γ (.app g y) T →
        ∀ G, Derives u Γ g G → ¬ Equal F G →
          DependentRules.Derivation u Γ (.conversion f g F) ∧ DependentRules.Derivation u Γ (.conversion x y A))

private theorem application_from_children (formed : Formed u Γ) (fn : Derives u Γ f F)
    (expose : Head.run fuel F [] = some (.pi A B,left))
    (ta : Derives u Γ (.app f x) T) (tb : Derives u Γ (.app g y) T)
    (functions : DependentRules.Derivation u Γ (.conversion f g F))
    (args : DependentRules.Derivation u Γ (.conversion x y A)) :
    DependentRules.Derivation u Γ (.conversion (.app f x) (.app g y) T) := by
  have fp := at_exposed_type formed fn expose
  obtain ⟨xA,result⟩ := application_parts formed ta fp
  obtain ⟨_,_,piSort⟩ := regularity formed fp
  obtain ⟨_,_,cod⟩ := (pi_parts piSort).2
  have common := applied_family cod xA
  obtain ⟨_,_,target⟩ := regularity formed ta
  have fe := DependentRules.Derivation.atType functions (.beta (ParamAgreement.run_compatible expose))
    (DependentRules.of_typing piSort)
  have apps := DependentRules.Derivation.appEq fe args
    (DependentRules.of_typing (.convert ta result.symm common)) (DependentRules.of_typing (.convert tb result.symm common))
  exact .atType apps result (DependentRules.of_typing target)

theorem Trace.exposed_pi_sound (tr : Trace u Γ a b T) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) (covered : tr.exposesPi formed = true) :
    DependentRules.Derivation u Γ (.conversion a b T) := by
  induction tr with
  | heads l r c ih =>
    have x := head_preserves formed ta l
    have y := head_preserves formed tb r
    exact .trans (.coreEq (DependentRules.of_typing ta) (DependentRules.of_typing x) (.beta (ParamAgreement.run_compatible l)))
      (.trans (ih formed x y covered) (.coreEq (DependentRules.of_typing y) (DependentRules.of_typing tb)
        (.beta (ParamAgreement.run_compatible r).symm)))
  | application fn e args fns _ _ =>
    obtain ⟨functions,arguments⟩ := recorded_substituted_children formed fn e ta tb args fns covered
    exact application_from_children formed fn e ta tb functions arguments
  | strict | identical | «variable» | bothLambda | etaLeft | etaRight => contradiction

theorem run_sound_after_substituting_head (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (shape : (run_trace formed ok).exposesPi formed = true) :
    DependentRules.Derivation u Γ (.conversion a b T) :=
  (run_trace formed ok).exposed_pi_sound formed ta tb shape

private theorem binder_from_child (l r : UnderBinder) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) (expose : Head.run fuel T [] = some (.pi A B,left))
    (child : Formed u (.ext Γ A) → Derives u (.ext Γ A) (l.term a) B → Derives u (.ext Γ A) (r.term b) B →
      DependentRules.Derivation u (.ext Γ A) (.conversion (l.term a) (r.term b) B)) :
    DependentRules.Derivation u Γ (.conversion a b T) := by
  have f := at_exposed_type formed ta expose
  have g := at_exposed_type formed tb expose
  obtain ⟨_,_,piSort⟩ := regularity formed f
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts piSort
  have refl {m} {Δ : Ctx m} {x type : Tm m} (p : Derives u Δ x type) : DependentRules.Derivation u Δ (.conversion x x type) :=
    .coreEq (DependentRules.of_typing p) (DependentRules.of_typing p) (.beta .refl)
  have eq := transported_bodies l r formed f g (refl dom) (refl cod) (refl piSort)
    (fun _ _ => child (.ext formed dom) (l.typed formed f) (r.typed formed g))
  obtain ⟨_,_,s⟩ := regularity formed ta
  exact .atType eq (type_unique f ta) (DependentRules.of_typing s)

theorem Trace.sound_from_heterogeneous_children (tr : Trace u Γ a b T) (obligations : tr.heterogeneousChildren)
    (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T) :
    DependentRules.Derivation u Γ (.conversion a b T) := by
  induction tr with
  | identical h => cases h; exact .coreEq (DependentRules.of_typing ta) (DependentRules.of_typing tb) (.beta .refl)
  | «variable» h => cases h; exact .coreEq (DependentRules.of_typing ta) (DependentRules.of_typing tb) (.beta .refl)
  | strict s => exact .strict (DependentRules.of_typing s) (DependentRules.of_typing ta) (DependentRules.of_typing tb)
  | heads l r c ih =>
    have x := head_preserves formed ta l
    have y := head_preserves formed tb r
    exact .trans (.coreEq (DependentRules.of_typing ta) (DependentRules.of_typing x) (.beta (ParamAgreement.run_compatible l)))
      (.trans (ih obligations formed x y) (.coreEq (DependentRules.of_typing y) (DependentRules.of_typing tb)
        (.beta (ParamAgreement.run_compatible r).symm)))
  | etaLeft e _ _ ih => exact binder_from_child .body .applyFresh formed ta tb e (ih obligations)
  | etaRight e _ _ ih => exact .symm (binder_from_child .body .applyFresh formed tb ta e (ih obligations))
  | bothLambda e _ _ ih => exact binder_from_child .body .body formed ta tb e (ih obligations)
  | @application _ Γ f F fuel left A B x y g T fn e args fns ihArg ihFn =>
    let tree := Trace.application (T := T) fn e args fns
    by_cases done : tree.composed = true
    · exact DependentRules.of_contextual (tree.composed_sound done formed ta tb)
    by_cases exposed : tree.exposesPi formed = true
    · exact tree.exposed_pi_sound formed ta tb exposed
    obtain ⟨G,typedG⟩ := app_function_typable tb
    obtain ⟨argOb,fnOb,missing⟩ := obligations
    by_cases common : Equal F G
    · obtain ⟨_,_,sort⟩ := regularity formed fn
      have gF := Derives.convert typedG common.symm sort
      have leftArg := (application_parts formed ta (at_exposed_type formed fn e)).1
      have rightArg := (application_parts formed tb (at_exposed_type formed gF e)).1
      exact application_from_children formed fn e ta tb (ihFn fnOb formed fn gF) (ihArg argOb formed leftArg rightArg)
    · have directed : fns.usesTypedEquality := Classical.byContradiction
        (fun neg => common ((fns.ordinary neg).2 formed fn typedG))
      obtain ⟨functions,arguments⟩ := missing (Bool.eq_false_iff.mpr done) directed formed
        (Bool.eq_false_iff.mpr exposed) ta tb G typedG common
      exact application_from_children formed fn e ta tb functions arguments

theorem run_sound_from_heterogeneous_children (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (obligations : (run_trace formed ok).heterogeneousChildren) :
    DependentRules.Derivation u Γ (.conversion a b T) :=
  (run_trace formed ok).sound_from_heterogeneous_children obligations formed ta tb

#print axioms run_sound_from_heterogeneous_children

-- Each earlier argument pair can itself acquire its type by contextual
-- conversion; extending Related preserves simultaneous congruence in that case.
theorem run_sound_at_contextual_instances {Θ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (formed : Formed u Γ) (telescope : DependentRules.Formed u Θ)
    (env : DependentRules.Related u Θ Γ σ τ)
    (dom : DependentRules.Derivation u Θ (.typing A (.univ kd i)))
    (cod : DependentRules.Derivation u (.ext Θ A) (.typing B (.univ kc j)))
    (f : Derives u Γ a (sub σ (.pi A B))) (g : Derives u Γ b (sub τ (.pi A B)))
    (ok : run u steps inferDepth depth Γ a b (sub σ (.pi A B)) fuel = some (true,left))
    (shape : (run_trace formed ok).familyBranch = true) :
    DependentRules.Derivation u Γ (.conversion a b (sub σ (.pi A B))) := by
  obtain ⟨d,c,p⟩ := env.pi_instances telescope dom cod
  exact (run_trace formed ok).family_sound shape formed rfl f g d c p

#print axioms run_sound_at_contextual_instances
#print axioms run_sound_after_substituting_head
end Omega.FormationTyping.RecursiveDecision
