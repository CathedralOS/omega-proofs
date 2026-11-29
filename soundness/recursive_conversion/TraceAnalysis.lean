import RecursiveDecision
import ApplicationAgreement
import Contextual
import FunctionEta

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual

-- The strict shortcut can compare terms with different syntax. Every
-- other leaf in this projection establishes ordinary definitional equality.
def Trace.usesStrict : Trace u Γ a b T → Prop
  | .strict _ => True
  | .identical _ | .variable _ => False
  | .heads _ _ child => child.usesStrict
  | .application _ _ args fns => args.usesStrict ∨ fns.usesStrict

-- Nothing is assumed about the types of the two subjects here. In particular
-- this result can justify using a function comparison before its arguments'
-- types have been transported, even though Rust ran the arguments first.
theorem Trace.ordinary (t : Trace u Γ a b T) (steps : ¬ t.usesStrict) :
    Equal a b ∧ Agree u Γ a b := by
  induction t with
  | strict => exact False.elim (steps trivial)
  | identical e => exact ⟨e ▸ .beta .refl,agree_same e⟩
  | «variable» e => cases e; exact ⟨.beta .refl,agree_same rfl⟩
  | heads l r _ child =>
    obtain ⟨e,agree⟩ := child steps
    exact ⟨(.beta (ParamAgreement.run_compatible l) : Equal _ _).trans
      (e.trans (.beta (ParamAgreement.run_compatible r).symm)),agree_heads l r agree⟩
  | application fn expose _ _ args fns =>
    obtain ⟨ea,_⟩ := args (fun h => steps (.inl h))
    obtain ⟨ef,agree⟩ := fns (fun h => steps (.inr h))
    exact ⟨.app ef ea,agree_applications (fun ctx => at_exposed_type ctx fn expose)
      (fun ctx tg => at_exposed_type ctx (agree.right_type ctx fn tg) expose) (ea.plug_arg _)⟩

-- A remaining obligation identifies a particular successful application
-- comparison. Both complete applications have the requested type. The two
-- functions have provably different types in the beta-and-universe calculus,
-- and the successful function comparison used strict proof irrelevance.
def Trace.needsTransport : Trace u Γ a b T → Prop
  | .strict _ | .identical _ | .variable _ => False
  | .heads _ _ child => child.needsTransport
  | @Trace.application _ _ _ f F _ _ _ _ x y g T _ _ args fns =>
    (Derives u Γ (.app f x) T ∧ Derives u Γ (.app g y) T ∧
      (∃ G, Derives u Γ g G ∧ ¬ Equal F G) ∧ fns.usesStrict) ∨
      args.needsTransport ∨ fns.needsTransport

theorem Trace.typed_or_transport (t : Trace u Γ a b T) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) : Same u Γ a b T ∨ t.needsTransport := by
  induction t with
  | strict sort => exact .inl (.strict sort (.base ta) (.base tb))
  | identical eq => exact .inl (.known (.core ta tb (eq ▸ .beta .refl)))
  | «variable» eq => cases eq; exact .inl (.known (.core ta tb (.beta .refl)))
  | heads l r _ child =>
    have hl := head_preserves formed ta l
    have hr := head_preserves formed tb r
    obtain e | obligation := child hl hr
    · exact .inl (.trans (.known (.core ta hl (.beta (ParamAgreement.run_compatible l))))
        (.trans e (.known (.core hr tb (.beta (ParamAgreement.run_compatible r).symm)))))
    · exact .inr obligation
  | @application f F fuel left A B x y g T fn expose argTrace fnTrace args fns =>
    obtain ⟨G,typedG⟩ := app_function_typable tb
    by_cases common : Equal F G
    · obtain ⟨_,_,formedF⟩ := regularity formed fn
      have gF := Derives.convert typedG common.symm formedF
      have fp := at_exposed_type formed fn expose
      have gp := at_exposed_type formed gF expose
      obtain ⟨xa,fiber⟩ := application_parts formed ta fp
      have ya := (application_parts formed tb gp).1
      obtain children | need := args xa ya
      · obtain functions | needFn := fns fn gF
        · have piSort := head_preserves formed formedF expose
          have fnEq := Judgment.atType functions (.beta (ParamAgreement.run_compatible expose)) piSort
          obtain ⟨_,_,cod⟩ := (pi_parts piSort).2
          have commonResult := applied_family cod xa
          have apps := Judgment.app fnEq children (.base (.convert ta fiber.symm commonResult))
            (.base (.convert tb fiber.symm commonResult))
          obtain ⟨_,_,target⟩ := regularity formed ta
          exact .inl (.atType apps fiber target)
        · exact .inr (.inr (.inr needFn))
      · exact .inr (.inr (.inl need))
    · have strict : fnTrace.usesStrict := by
        apply Classical.byContradiction
        intro noStrict
        exact common ((fnTrace.ordinary noStrict).2 formed fn typedG)
      exact .inr (.inl ⟨ta,tb,⟨G,typedG,common⟩,strict⟩)

theorem Trace.sound (t : Trace u Γ a b T) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) (covered : ¬ t.needsTransport) : Same u Γ a b T :=
  (t.typed_or_transport formed ta tb).resolve_right covered

-- Strict argument comparisons are permitted at every depth. A transported
-- function type can be needed only if a strict step occurs in the subtree
-- that compares functions at an application.
def Trace.strictInFunctions : Trace u Γ a b T → Prop
  | .strict _ | .identical _ | .variable _ => False
  | .heads _ _ sub => sub.strictInFunctions
  | .application _ _ args fns => args.strictInFunctions ∨ fns.usesStrict

private theorem Trace.transport_uses_strict (t : Trace u Γ a b T) (h : t.needsTransport) :
    t.strictInFunctions ∧ t.usesStrict := by
  induction t with
  | strict | identical | «variable» => exact False.elim h
  | heads _ _ _ ih => exact ih h
  | application _ _ _ _ args fns =>
    obtain ⟨_,_,_,s⟩ | sub | sub := h
    · exact ⟨.inr s,.inr s⟩
    · exact ⟨.inl (args sub).1,.inl (args sub).2⟩
    · exact ⟨.inr (fns sub).2,.inr (fns sub).2⟩

theorem run_sound (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (functions : ¬ (run_trace formed ok).strictInFunctions) : Same u Γ a b T :=
  (run_trace formed ok).sound formed ta tb (fun h => functions ((run_trace formed ok).transport_uses_strict h).1)

-- Compute which comparisons already carry all their typing evidence. This
-- traversal consumes the recorded execution. It never asks the comparator
-- for another decision, or checks a function again at its sibling's type.
structure Analysis (t : Trace u Γ a b T) where
  core : Option (PLift (Equal a b))
  types : Option (PLift (Agree u Γ a b))
  covered : Option (PLift (Formed u Γ → ¬ t.needsTransport))

def Trace.analyze (t : Trace u Γ a b T) : Analysis t :=
  match t with
  | @Trace.strict _ _ _ T l a b sort => by
    if same : SpineInference.sameTerm a b = true then
      have e := (SpineInference.term_equal _ _).mp same
      exact ⟨some ⟨e ▸ .beta .refl⟩,some ⟨agree_same e⟩,some ⟨fun _ => id⟩⟩
    else exact ⟨none,none,some ⟨fun _ => id⟩⟩
  | .identical e => by exact ⟨some ⟨e ▸ .beta .refl⟩,some ⟨agree_same e⟩,some ⟨fun _ => id⟩⟩
  | .variable e => by cases e; exact ⟨some ⟨.beta .refl⟩,some ⟨agree_same rfl⟩,some ⟨fun _ => id⟩⟩
  | .heads l r c => by
    let child := c.analyze
    exact ⟨child.core.map (fun e => ⟨(.beta (ParamAgreement.run_compatible l) : Equal _ _).trans
      (e.down.trans (.beta (ParamAgreement.run_compatible r).symm))⟩),
      child.types.map (fun e => ⟨agree_heads l r e.down⟩),child.covered⟩
  | @Trace.application _ _ _ f F fuel left A B x y g T fn expose args fns => by
    let ca := args.analyze
    let cf := fns.analyze
    refine ⟨(do let ef ← cf.core; let ea ← ca.core; return ⟨.app ef.down ea.down⟩),
      (do let agree ← cf.types
          let fiber ← FunctionEta.fibers B x y ca.core
          return ⟨agree_applications (fun ctx => at_exposed_type ctx fn expose)
            (fun ctx tg => at_exposed_type ctx (Agree.right_type agree.down ctx fn tg) expose) fiber.down⟩),?_⟩
    exact do
      let agree ← cf.types
      let ac ← ca.covered
      let fc ← cf.covered
      return ⟨by
        intro ctx
        rintro (⟨_,_,⟨G,tg,apart⟩,_⟩ | bad | bad)
        · exact apart (agree.down ctx fn tg)
        · exact ac.down ctx bad
        · exact fc.down ctx bad⟩

#print axioms Trace.ordinary
#print axioms Trace.typed_or_transport
#print axioms Trace.sound
#print axioms run_sound
end Omega.FormationTyping.RecursiveDecision
