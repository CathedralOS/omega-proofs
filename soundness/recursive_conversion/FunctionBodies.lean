import Contextual
import ApplicationAgreement

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual FunctionEta

-- With two lambdas Rust opens both bodies. With one, it applies the
-- other function to the freshly bound variable, preserving its scope.
inductive UnderBinder where
  | body
  | applyFresh

def UnderBinder.term (side : UnderBinder) (f : Tm n) : Tm (n+1) :=
  match side with
  | .body => bodyAt f
  | .applyFresh => freshApp f

theorem UnderBinder.typed (side : UnderBinder) (ctx : Formed u Γ) (f : Derives u Γ t (.pi A B)) :
    Derives u (.ext Γ A) (side.term t) B := by
  cases side with
  | body => exact body_typed ctx f
  | applyFresh => exact fresh_typed f

private theorem expansion (s : UnderBinder) (ctx : Formed u Γ) (fn : Derives u Γ f (.pi A B)) :
    Converts u Γ f (.lam A (s.term f)) (.pi A B) := by
  cases s with
  | body => exact expand ctx fn
  | applyFresh =>
    obtain ⟨_,_,piSort⟩ := regularity ctx fn
    obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts piSort
    exact .eta fn piSort (.lam dom cod (fresh_typed fn))

-- Reuse the codomain under a convertible binder. The identity substitution
-- changes only the type assigned to the newest variable in the context.
theorem atAlignedDomain (ctx : Formed u Γ) (fn : Derives u Γ f T)
    (expose : Head.run fuel T [] = some (.pi D B,left)) (same : Equal D A) (sortedA : Sorted u Γ A) :
    Derives u Γ f (.pi A B) := by
  have native := at_exposed_type ctx fn expose
  obtain ⟨_,_,piSort⟩ := regularity ctx native
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts piSort
  obtain ⟨_,_,target⟩ := sortedA
  have env : ∀ i, Derives u (.ext Γ A) (Tm.var i) (sub Tm.var ((Ctx.ext Γ D).get i)) := by
    intro i
    rw [sub_vars]
    refine Fin.cases ?_ (fun j => Derives.var j.succ) i
    exact .convert (.var 0) (same.rename Fin.succ).symm (rename dom Fin.succ (.ext Γ A) (fun _ => rfl))
  have cod' := substitute cod Tm.var (.ext Γ A) env
  simp only [sub_vars] at cod'
  exact .convert native (.pi same (.beta .refl)) (.pi target cod')

-- The two functions may return different written types under the same
-- binder. Expand each at its native Pi, and transport the whole right
-- expansion through the established equality of the function types.
theorem fromNativeBodies (l r : UnderBinder) (ctx : Formed u Γ)
    (ta : Derives u Γ a L) (tb : Derives u Γ b R)
    (f : Derives u Γ a (.pi A B)) (g : Derives u Γ b (.pi A C))
    (sortL : Derives u Γ L (.univ k i)) (types : Same u Γ L R (.univ k i))
    (child : Same u (.ext Γ A) (l.term a) (r.term b) B) : Same u Γ a b L := by
  obtain ⟨_,_,piSort⟩ := regularity ctx f
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts piSort
  obtain ⟨_,_,sortR⟩ := regularity ctx tb
  have leftExpand := Judgment.known (expansion l ctx f)
  have rightExpand := Judgment.atType (.known (expansion r ctx g)) (type_unique g tb) sortR
  have underL := Judgment.trans leftExpand (.lambdaEq dom cod child)
  exact .trans (.atType underL (type_unique f ta) sortL)
    (.transportEq (.symm rightExpand) (.symm types) sortL)

theorem fromFunctionBodies (l r : UnderBinder) (ctx : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (expose : Head.run fuel T [] = some (.pi A B,left))
    (child : Same u (.ext Γ A) (l.term a) (r.term b) B) : Same u Γ a b T := by
  obtain ⟨_,_,s⟩ := regularity ctx ta
  exact fromNativeBodies l r ctx ta tb (at_exposed_type ctx ta expose) (at_exposed_type ctx tb expose) s (.known (.core s s (.beta .refl))) child

#print axioms atAlignedDomain
#print axioms fromNativeBodies
#print axioms fromFunctionBodies
end Omega.FormationTyping.RecursiveDecision
