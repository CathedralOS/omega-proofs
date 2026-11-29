import TraceAnalysis
import NeutralConversion

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual NeutralConversion

-- Rust visits arguments before functions. The finished trace lets the proof
-- recover the functions' two native types before using the argument verdict.
private structure Replay (u : Nat) (Γ : Ctx n) (a b : Tm n) where
  cursor : (F : Tm n) → Derives u Γ a F → Nat → Option (Cursor u Γ a b)
  argument : (L R : Tm n) → (k : Kind) → (l : Level) → Nat →
    Option { _left : Nat // ArgEvidence u Γ a b L R k l }

private def identicalReplay (e : a = b) : Replay u Γ a b := by
  subst b
  refine ⟨fun F typed budget => some ⟨_,Γ,Tm.var,Tm.var,F,budget,?_⟩,?_⟩
  · intro ctx _ _
    simp only [sub_vars]
    exact ⟨ctx,Coherence.identity _,regularity ctx typed,typed,typed,.known (.core typed typed (.beta .refl))⟩
  · exact fun _ _ _ _ budget => some ⟨budget,fun _ ta _ _ _ => .known (.core ta ta (.beta .refl))⟩

private theorem fromHeads (lh : Head.run fuel a [] = some (h,mid)) (rh : Head.run mid b [] = some (j,left))
    (formed : Formed u Γ) (ta : Derives u Γ a L) (tb : Derives u Γ b R)
    (sort : Derives u Γ L (.univ k l)) (types : Same u Γ L R (.univ k l)) (child : Same u Γ h j L) :
    Same u Γ a b L := by
  have lb := Judgment.known (u := u) (.core ta (head_preserves formed ta lh) (.beta (ParamAgreement.run_compatible lh)))
  have rb := Judgment.known (u := u) (.core (head_preserves formed tb rh) tb (.beta (ParamAgreement.run_compatible rh).symm))
  exact .trans lb (.trans child (.transportEq rb (.symm types) sort))

private def headCursor (lh : Head.run fuel a [] = some (h,mid)) (rh : Head.run mid b [] = some (j,left))
    (c : Cursor u Γ h j) : Cursor u Γ a b :=
  ⟨c.arity,c.telescope,c.lhs,c.rhs,c.family,c.fuel,by
    rintro ctx ⟨_,ta⟩ ⟨_,tb⟩
    have hl := head_preserves ctx ta lh
    have hr := head_preserves ctx tb rh
    obtain ⟨tel,env,⟨k,l,sort⟩,nh,nj,eq⟩ := c.sound ctx ⟨_,hl⟩ ⟨_,hr⟩
    have sl := Declarative.substitute sort _ Γ env.left
    have sr := Declarative.substitute sort _ Γ env.right
    have la := Derives.convert ta (type_unique hl nh) sl
    have rb := Derives.convert tb (type_unique hr nj) sr
    exact ⟨tel,env,⟨k,l,sort⟩,la,rb,fromHeads lh rh ctx la rb sl (env.terms sort) eq⟩⟩

-- An earlier argument can supply the very function type that a later
-- application needs to expose. Once both intermediate results have a common
-- native type, keep its instantiated form in the ambient context.
private def specialize (steps : Nat) (c : Cursor u Γ a b) : Cursor u Γ a b :=
  let L := sub c.lhs c.family
  let R := sub c.rhs c.family
  match ConversionDecision.termEquality steps R L c.fuel with
  | none => c
  | some ⟨left,sameType⟩ => ⟨_,Γ,Tm.var,Tm.var,L,left,by
    intro ctx ta tb
    obtain ⟨_,_,_,native,other,eq⟩ := c.sound ctx ta tb
    obtain ⟨k,l,sorted⟩ := regularity ctx native
    simp only [sub_vars]
    exact ⟨ctx,Coherence.identity _,⟨k,l,sorted⟩,native,.convert other sameType sorted,eq⟩⟩

private def replay (formed : Formed u Γ) (steps depth : Nat) (tr : Trace u Γ a b Q) : Replay u Γ a b :=
  match tr with
  | @Trace.strict _ _ _ Q level a b strict =>
    ⟨fun _ _ _ => none,fun L _ _ _ budget =>
      if same : SpineInference.sameTerm Q L then
        some ⟨budget,fun _ ta tb sort types => by
          have eq := (SpineInference.term_equal _ _).mp same
          subst L
          exact .strict strict (.base ta) (.convert (.base tb) (.symm types) sort)⟩
      else none⟩
  | .identical e => identicalReplay e
  | .variable e => identicalReplay (congrArg Tm.var e)
  | .heads lh rh child =>
    let sub := replay formed steps depth child
    ⟨fun F ta budget => (sub.cursor F (head_preserves formed ta lh) budget).map (headCursor lh rh),
      fun L R k l budget => do
        let ⟨left,childEq⟩ ← sub.argument L R k l budget
        return ⟨left,fun ctx ta tb sort types => fromHeads lh rh ctx ta tb sort types
          (childEq ctx (head_preserves ctx ta lh) (head_preserves ctx tb rh) sort types)⟩⟩
  | @Trace.application _ _ _ f F _ _ _ _ x y g _ fn _ args fns =>
    let functions := replay formed steps depth fns
    let arguments := replay formed steps depth args
    let result := fun budget => do
      let c ← functions.cursor F fn budget
      let next ← advanceWith u steps depth Γ f g x y c arguments.argument
      return specialize steps next
    ⟨fun _ _ => result,fun _ _ _ _ budget => do
      let c ← result budget
      return ⟨c.fuel,fun ctx ta tb sort _ => by
        obtain ⟨_,_,_,native,_,eq⟩ := c.sound ctx ⟨_,ta⟩ ⟨_,tb⟩
        exact .atType eq (type_unique native ta) sort⟩⟩

-- The additional budget bounds reconstruction of the telescope. It does
-- not change a single verdict or the remaining fuel of the recorded run.
def replayApplications (formed : Formed u Γ) (steps depth budget : Nat) (tr : Trace u Γ a b T)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) : Option (PLift (Same u Γ a b T)) := do
  let c ← (replay formed steps depth tr).cursor T ta budget
  return ⟨by
    obtain ⟨_,_,_,native,_,eq⟩ := c.sound formed ⟨_,ta⟩ ⟨_,tb⟩
    obtain ⟨_,_,sort⟩ := regularity formed ta
    exact .atType eq (type_unique native ta) sort⟩

#print axioms replayApplications
end Omega.FormationTyping.RecursiveDecision
