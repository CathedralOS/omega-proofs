import TraceReplay
import DependentPiInversion

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual NeutralConversion DependentPiInversion

-- The unreduced telescope contains an application. Its head can be a bound
-- variable, so reducing it before the two substitutions cannot reveal a Pi.
structure BetaFamily {Γ : Ctx n} (c : Cursor u Γ f g) where
  head : Tm c.arity
  index : Tm c.arity
  parameter : Tm n
  domain : Tm (n+1)
  codomain : Tm (n+2)
  application : c.family = .app head index
  leftHead : sub c.lhs head = .lam parameter (.pi domain codomain)
  rightHead : sub c.rhs head = .lam parameter (.pi domain codomain)

def betaFamily {Γ : Ctx n} (c : Cursor u Γ f g) : Option (BetaFamily c) :=
  match app : c.family with
  | .app h z =>
    match lh : sub c.lhs h with
    | .lam P (.pi D E) =>
      if rhs : SpineInference.sameTerm (sub c.rhs h) (.lam P (.pi D E)) then
        some ⟨h,z,P,D,E,app,lh,(SpineInference.term_equal _ _).mp rhs⟩
      else none
    | _ => none
  | _ => none

-- Recover both substitutions from the recorded function child, without
-- running either argument comparison again.
def Trace.recordedCursor (tr : Trace u Γ a b T) (formed : Formed u Γ) (typed : Derives u Γ a T) :
    Option (Cursor u Γ a b) :=
  match tr with
  | .identical h => some (identicalCursor h typed 0)
  | .variable h => some (identicalCursor (congrArg Tm.var h) typed 0)
  | .heads l r child => (child.recordedCursor formed (head_preserves formed typed l)).map (headCursor l r)
  | .application fn e args fns => do
    let c ← fns.recordedCursor formed fn
    recordedApplication c fn e args
  | _ => none

def Trace.exposesPi (tr : Trace u Γ a b T) (formed : Formed u Γ) : Bool :=
  match tr with
  | .heads _ _ child => child.exposesPi formed
  | .application fn _ args fns =>
    args.recordedArgument && ((fns.recordedCursor formed fn).any fun c => (betaFamily c).isSome)
  | _ => false

private theorem at_contracted_pi (formed : Formed u Γ)
    (typed : Derives u Γ f (.app (.lam P (.pi D E)) z)) : Derives u Γ f (plug z (.pi D E)) := by
  obtain ⟨_,_,valid⟩ := regularity formed typed
  exact .convert typed (.beta .contract) (wh_preserves formed valid .beta)

-- Given the two instantiated function types, a typed path supplies the
-- domain equality needed to interpret the recorded argument comparison.
-- The function equality itself comes from the function child's cursor.
private theorem children_with_domains (formed : Formed u Γ) (c : Cursor u Γ f g)
    (fn : Derives u Γ f F) (expose : Head.run fuel F [] = some (.pi Q C,left))
    (ta : Derives u Γ (.app f x) T) (tb : Derives u Γ (.app g y) T)
    (leftPi : Derives u Γ f (.pi A B)) (rightPi : Derives u Γ g (.pi R S))
    (relation : EqD u Γ A R (.univ kd i))
    (args : Trace u Γ x y Q) (recorded : args.recordedArgument = true) :
    EqD u Γ f g F ∧ EqD u Γ x y Q := by
  obtain ⟨_,_,_,cf,_,functions⟩ := c.sound formed ⟨_,fn⟩ (app_function_typable tb)
  obtain ⟨_,_,sf⟩ := regularity formed fn
  have eqf := DependentRules.Derivation.atType (DependentRules.of_contextual functions) (type_unique cf fn)
    (DependentRules.of_typing sf)
  have fp := at_exposed_type formed fn expose
  obtain ⟨_,_,p⟩ := regularity formed fp
  obtain ⟨_,_,q⟩ := (pi_parts p).1
  have align := (PiEquality.pi_injective (type_unique leftPi fp)).1
  have leftArg := (application_parts formed ta fp).1
  have rightArg := (application_parts formed tb rightPi).1
  have yA := DependentRules.Derivation.convert (DependentRules.of_typing rightArg) (.symm relation)
    (DependentRules.typed_sides relation).1
  exact ⟨eqf,recorded_argument_in_rules args recorded (DependentRules.of_typing leftArg)
    (.coreConvert yA align (DependentRules.of_typing q))⟩

theorem substituted_children {Γ : Ctx n} (formed : Formed u Γ) (c : Cursor u Γ f g) (family : BetaFamily c)
    (fn : Derives u Γ f F) (expose : Head.run fuel F [] = some (.pi Q C,left))
    (ta : Derives u Γ (.app f x) T) (tb : Derives u Γ (.app g y) T)
    (args : Trace u Γ x y Q) (recorded : args.recordedArgument = true) :
    EqD u Γ f g F ∧ EqD u Γ x y Q := by
  obtain ⟨tel,env,⟨_,_,sorted⟩,cf,cg,_⟩ := c.sound formed ⟨_,fn⟩ (app_function_typable tb)
  rw [family.application] at sorted cf cg
  obtain ⟨K,L,head,arg,_⟩ := application_origin sorted
  have lh := Declarative.substitute head c.lhs Γ env.left
  rw [family.leftHead] at lh
  obtain ⟨M,⟨_,_,parameter⟩,body,native⟩ := lambda_parts lh
  obtain ⟨⟨_,_,domain⟩,⟨_,_,codomain⟩⟩ := pi_parts body
  have ctx := Formed.ext formed parameter
  have si := (domain.scope ctx.scope).2
  have sj := (codomain.scope (Formed.ext ctx domain).scope).2
  have eq := DependentRules.of_contextual (env.terms arg)
  have align := (PiEquality.pi_injective native).1
  have indexEq := DependentRules.Derivation.atType eq align.symm (DependentRules.of_typing parameter)
  have path := Path.contextual (DependentRules.of_typing parameter) (DependentRules.of_typing domain)
    (DependentRules.of_typing codomain) si sj indexEq
  simp only [sub,family.leftHead] at cf
  simp only [sub,family.rightHead] at cg
  exact children_with_domains formed c fn expose ta tb (at_contracted_pi formed cf) (at_contracted_pi formed cg)
    (path_invert path).1.domain args recorded

-- Even when the two substituted family heads differ in syntax, the two
-- exposed Pis already convert. Inverting only their domains would give
-- the missing argument transport for any cursor with these reductions.
theorem exposed_children_of_inversion (formed : Formed u Γ) (c : Cursor u Γ f g)
    (fn : Derives u Γ f F) (e : Head.run fuel F [] = some (.pi Q C,left))
    (ta : Derives u Γ (.app f x) T) (tb : Derives u Γ (.app g y) T)
    (lh : Head.run fl (sub c.lhs c.family) [] = some (.pi A B,ll))
    (rh : Head.run fr (sub c.rhs c.family) [] = some (.pi R S,rr))
    (args : Trace u Γ x y Q) (recorded : args.recordedArgument = true) :
    (∃ k l, EqD u Γ (.pi A B) (.pi R S) (.univ k l)) ∧
      (InvertDomain u Γ → EqD u Γ f g F ∧ EqD u Γ x y Q) := by
  obtain ⟨_,env,⟨_,_,sorted⟩,cf,cg,_⟩ := c.sound formed ⟨_,fn⟩ (app_function_typable tb)
  have bridge := DependentRules.of_contextual (env.terms sorted)
  have sl := Declarative.substitute sorted c.lhs Γ env.left
  have sr := Declarative.substitute sorted c.rhs Γ env.right
  have hl := DependentRules.Derivation.coreEq (DependentRules.of_typing sl)
    (DependentRules.of_typing (head_preserves formed sl lh)) (.beta (ParamAgreement.run_compatible lh))
  have hr := DependentRules.Derivation.coreEq (DependentRules.of_typing sr)
    (DependentRules.of_typing (head_preserves formed sr rh)) (.beta (ParamAgreement.run_compatible rh))
  have pis := DependentRules.Derivation.trans (.symm hl) (.trans bridge hr)
  refine ⟨⟨_,_,pis⟩,fun invert => ?_⟩
  obtain ⟨_,_,domains⟩ := invert pis
  exact children_with_domains formed c fn e ta tb (at_exposed_type formed cf lh) (at_exposed_type formed cg rh)
    domains args recorded

#print axioms substituted_children

theorem recorded_substituted_children (formed : Formed u Γ)
    (fn : Derives u Γ f F) (e : Head.run fuel F [] = some (.pi Q B,left))
    (ta : Derives u Γ (.app f x) T) (tb : Derives u Γ (.app g y) T)
    (args : Trace u Γ x y Q) (fns : Trace u Γ f g F)
    (covered : (Trace.application (T := T) fn e args fns).exposesPi formed = true) :
    EqD u Γ f g F ∧ EqD u Γ x y Q := by
  obtain ⟨arg,found⟩ := Bool.and_eq_true_iff.mp covered
  cases eq : fns.recordedCursor formed fn with
  | none => simp [eq] at found
  | some c =>
    have valid : (betaFamily c).isSome := by simpa [eq] using found
    exact substituted_children formed c ((betaFamily c).get valid) fn e ta tb args arg

#print axioms exposed_children_of_inversion
#print axioms recorded_substituted_children
end Omega.FormationTyping.RecursiveDecision
