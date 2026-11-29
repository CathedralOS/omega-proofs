import RecursiveDecision
import ApplicationAgreement
import FunctionBodies
import FunctionEta

namespace Omega.FormationTyping.RecursiveDecision
open Omega.Dependent Omega.IndexTyping Declarative Contextual

-- Strict proof irrelevance and opening a function at its shared domain
-- require typing. Other branches preserve beta and universe equality.
def Trace.usesTypedEquality : Trace u Γ a b T → Prop
  | .strict _ | .etaLeft .. | .etaRight .. | .bothLambda .. => True
  | .identical _ | .variable _ => False
  | .heads _ _ child => child.usesTypedEquality
  | .application _ _ args fns => args.usesTypedEquality ∨ fns.usesTypedEquality

-- Nothing is assumed about the types of the two subjects here. In particular
-- this result can justify using a function comparison before its arguments'
-- types have been transported, even though Rust ran the arguments first.
theorem Trace.ordinary (t : Trace u Γ a b T) (steps : ¬ t.usesTypedEquality) :
    Equal a b ∧ Agree u Γ a b := by
  induction t with
  | strict | etaLeft | etaRight | bothLambda => exact False.elim (steps trivial)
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
-- and the successful function comparison used a type-directed rule.
def Trace.needsTransport : Trace u Γ a b T → Prop
  | .strict _ | .identical _ | .variable _ => False
  | .heads _ _ child => child.needsTransport
  | .etaLeft _ _ child | .etaRight _ _ child | .bothLambda _ _ child => child.needsTransport
  | @Trace.application _ _ _ f F _ _ _ _ x y g T _ _ args fns =>
    (Derives u Γ (.app f x) T ∧ Derives u Γ (.app g y) T ∧
      (∃ G, Derives u Γ g G ∧ ¬ Equal F G) ∧ fns.usesTypedEquality) ∨
      args.needsTransport ∨ fns.needsTransport

private theorem underBinder {P : Prop} (l r : UnderBinder) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) (expose : Head.run fuel T [] = some (.pi A B,left))
    (child : Formed u (.ext Γ A) → Derives u (.ext Γ A) (l.term a) B → Derives u (.ext Γ A) (r.term b) B →
      Same u (.ext Γ A) (l.term a) (r.term b) B ∨ P) : Same u Γ a b T ∨ P := by
  have f := at_exposed_type formed ta expose
  have g := at_exposed_type formed tb expose
  obtain ⟨_,_,sort⟩ := regularity formed f
  obtain ⟨_,_,domain⟩ := (pi_parts sort).1
  exact (child (.ext formed domain) (l.typed formed f) (r.typed formed g)).imp_left
    (fromFunctionBodies l r formed ta tb expose)

theorem Trace.typed_or_transport (t : Trace u Γ a b T) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) : Same u Γ a b T ∨ t.needsTransport := by
  induction t with
  | strict sort => exact .inl (.strict sort (.base ta) (.base tb))
  | identical eq => exact .inl (.known (.core ta tb (eq ▸ .beta .refl)))
  | «variable» eq => cases eq; exact .inl (.known (.core ta tb (.beta .refl)))
  | heads l r _ child =>
    have hl := head_preserves formed ta l
    have hr := head_preserves formed tb r
    obtain e | obligation := child formed hl hr
    · exact .inl (.trans (.known (.core ta hl (.beta (ParamAgreement.run_compatible l))))
        (.trans e (.known (.core hr tb (.beta (ParamAgreement.run_compatible r).symm)))))
    · exact .inr obligation
  | etaLeft expose _ _ child => exact underBinder .body .applyFresh formed ta tb expose child
  | etaRight expose _ _ child => exact (underBinder .body .applyFresh formed tb ta expose child).imp_left Judgment.symm
  | bothLambda expose _ _ child => exact underBinder .body .body formed ta tb expose child
  | @application _ Γ f F fuel left A B x y g T fn expose argTrace fnTrace args fns =>
    obtain ⟨G,typedG⟩ := app_function_typable tb
    by_cases common : Equal F G
    · obtain ⟨_,_,formedF⟩ := regularity formed fn
      have gF := Derives.convert typedG common.symm formedF
      have fp := at_exposed_type formed fn expose
      have gp := at_exposed_type formed gF expose
      obtain ⟨xa,fiber⟩ := application_parts formed ta fp
      have ya := (application_parts formed tb gp).1
      obtain children | need := args formed xa ya
      · obtain functions | needFn := fns formed fn gF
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
    · have strict : fnTrace.usesTypedEquality := by
        apply Classical.byContradiction
        intro noStrict
        exact common ((fnTrace.ordinary noStrict).2 formed fn typedG)
      exact .inr (.inl ⟨ta,tb,⟨G,typedG,common⟩,strict⟩)

theorem Trace.sound (t : Trace u Γ a b T) (formed : Formed u Γ)
    (ta : Derives u Γ a T) (tb : Derives u Γ b T) (covered : ¬ t.needsTransport) : Same u Γ a b T :=
  (t.typed_or_transport formed ta tb).resolve_right covered

-- Strict argument comparisons are permitted at every depth. A transported
-- function type can be needed only if a type-directed rule occurs in the subtree
-- that compares functions at an application.
def Trace.typedEqualityInFunctions : Trace u Γ a b T → Prop
  | .strict _ | .identical _ | .variable _ => False
  | .heads _ _ sub => sub.typedEqualityInFunctions
  | .etaLeft _ _ sub | .etaRight _ _ sub | .bothLambda _ _ sub => sub.typedEqualityInFunctions
  | .application _ _ args fns => args.typedEqualityInFunctions ∨ fns.usesTypedEquality

private theorem Trace.transport_uses_typed_equality (t : Trace u Γ a b T) (h : t.needsTransport) :
    t.typedEqualityInFunctions ∧ t.usesTypedEquality := by
  induction t with
  | strict | identical | «variable» => exact False.elim h
  | heads _ _ _ ih => exact ih h
  | etaLeft _ _ _ ih | etaRight _ _ _ ih | bothLambda _ _ _ ih => exact ⟨(ih h).1,trivial⟩
  | application _ _ _ _ args fns =>
    obtain ⟨_,_,_,s⟩ | sub | sub := h
    · exact ⟨.inr s,.inr s⟩
    · exact ⟨.inl (args sub).1,.inl (args sub).2⟩
    · exact ⟨.inr (fns sub).2,.inr (fns sub).2⟩

theorem run_sound (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (functions : ¬ (run_trace formed ok).typedEqualityInFunctions) : Same u Γ a b T :=
  (run_trace formed ok).sound formed ta tb (fun h => functions ((run_trace formed ok).transport_uses_typed_equality h).1)

-- A strict function has a strict result at every well-typed application.
-- Compare the complete applications at that result, then transport back to
-- the public type. The arguments can have different native domains.
theorem strictApplication (formed : Formed u Γ) (fn : Derives u Γ f F)
    (strict : Derives u Γ F (.univ .strict l))
    (expose : Head.run fuel F [] = some (.pi A B,rest))
    (left : Derives u Γ (.app f x) T) (right : Derives u Γ (.app g y) T) :
    Same u Γ (.app f x) (.app g y) T := by
  have piSort := head_preserves formed strict expose
  obtain ⟨⟨_,_,dom⟩,⟨k,_,cod⟩⟩ := pi_parts piSort
  have kind := (PiEquality.univ_injective (type_unique (Derives.pi dom cod) piSort)).1
  subst k
  obtain ⟨arg,result⟩ := application_parts formed left (at_exposed_type formed fn expose)
  have target := applied_family cod arg
  obtain ⟨_,_,sort⟩ := regularity formed left
  exact .atType (.strict target (.base (.convert left result.symm target))
    (.base (.convert right result.symm target))) result sort

-- A terminal comparison uses only strictness or equality of the reduced
-- heads. Its non-strict branch recovers both terms' native types.
private theorem terminal_evidence (t : Trace u Γ a b T) (flat : t.terminal = true) :
    (∃ l, Derives u Γ T (.univ .strict l)) ∨ (Equal a b ∧ Agree u Γ a b) := by
  induction t with
  | strict s => exact .inl ⟨_,s⟩
  | identical e => exact .inr ⟨e ▸ .beta .refl,agree_same e⟩
  | «variable» e => cases e; exact .inr ⟨.beta .refl,agree_same rfl⟩
  | heads l r _ ih =>
    obtain strict | ⟨eq,h⟩ := ih flat
    · exact .inl strict
    · exact .inr ⟨(.beta (ParamAgreement.run_compatible l) : Equal _ _).trans
        (eq.trans (.beta (ParamAgreement.run_compatible r).symm)),agree_heads l r h⟩
  | application | etaLeft | etaRight | bothLambda => contradiction

theorem terminal_application (formed : Formed u Γ) (fn : Derives u Γ f F)
    (expose : Head.run fuel F [] = some (.pi A B,left)) (fns : Trace u Γ f g F) (terminal : fns.terminal = true)
    (ta : Derives u Γ (.app f x) T) (tb : Derives u Γ (.app g y) T)
    (child : Derives u Γ x A → Derives u Γ y A → Same u Γ x y A) :
    Same u Γ (.app f x) (.app g y) T := by
  obtain ⟨l,s⟩ | ⟨equal,agree⟩ := terminal_evidence fns terminal
  · exact strictApplication formed fn s expose ta tb
  · have rightFn := agree.right_type formed fn (app_function_typable tb)
    have fp := at_exposed_type formed fn expose
    have gp := at_exposed_type formed rightFn expose
    obtain ⟨xa,result⟩ := application_parts formed ta fp
    have ya := (application_parts formed tb gp).1
    obtain ⟨_,_,piSort⟩ := regularity formed fp
    obtain ⟨_,_,cod⟩ := (pi_parts piSort).2
    have resultSort := applied_family cod xa
    obtain ⟨_,_,goal⟩ := regularity formed ta
    exact .atType (.app (.known (.core fp gp equal)) (child xa ya)
      (.base (.convert ta result.symm resultSort)) (.base (.convert tb result.symm resultSort))) result goal

theorem Trace.direct_sound (t : Trace u Γ a b T) (covered : t.direct = true)
    (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T) : Same u Γ a b T := by
  induction t with
  | strict s => exact .strict s (.base ta) (.base tb)
  | identical e => exact .known (.core ta tb (e ▸ .beta .refl))
  | «variable» e => cases e; exact .known (.core ta tb (.beta .refl))
  | heads l r _ ih =>
    have hl := head_preserves formed ta l
    have hr := head_preserves formed tb r
    exact .trans (.known (.core ta hl (.beta (ParamAgreement.run_compatible l))))
      (.trans (ih covered formed hl hr) (.known (.core hr tb (.beta (ParamAgreement.run_compatible r).symm))))
  | etaLeft expose _ _ ih =>
    exact (underBinder .body .applyFresh formed ta tb expose (fun c l r => .inl (ih covered c l r))).elim id False.elim
  | etaRight expose _ _ ih =>
    exact .symm ((underBinder .body .applyFresh formed tb ta expose (fun c l r => .inl (ih covered c l r))).elim id False.elim)
  | bothLambda expose _ _ ih =>
    exact (underBinder .body .body formed ta tb expose (fun c l r => .inl (ih covered c l r))).elim id False.elim
  | @application _ Γ f F fuel left A B x y g T fn expose args fns ih _ =>
    obtain ⟨terminal,sub⟩ := Bool.and_eq_true_iff.mp covered
    exact terminal_application formed fn expose fns terminal ta tb (ih sub formed)

private theorem terminal_at_zero (t : Trace u Γ a b T) (h : t.height = 0) : t.terminal = true := by
  induction t with
  | strict | identical | «variable» => rfl
  | heads _ _ _ ih => exact ih h
  | application | bothLambda | etaLeft | etaRight => simp [Trace.height] at h

theorem Trace.direct_through_one (t : Trace u Γ a b T) (h : t.height ≤ 1) : t.direct = true := by
  induction t with
  | strict | identical | «variable» => rfl
  | heads _ _ _ ih => exact ih h
  | bothLambda _ _ _ ih | etaLeft _ _ _ ih | etaRight _ _ _ ih =>
    simp only [Trace.height] at h
    exact ih (by omega)
  | application _ _ args fns ih _ =>
    simp only [Trace.height] at h
    have hf := Nat.le_max_right args.height fns.height
    have ha := Nat.le_max_left args.height fns.height
    exact Bool.and_eq_true_iff.mpr ⟨terminal_at_zero fns (by omega),ih (by omega)⟩

-- Every completed public comparison at these observation depths has a
-- derivation, even if one of its internal comparisons uses strictness.
theorem run_sound_through_two (formed : Formed u Γ) (ta : Derives u Γ a T) (tb : Derives u Γ b T)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left)) (limit : depth ≤ 2) :
    Same u Γ a b T :=
  let t := run_trace formed ok
  t.direct_sound (t.direct_through_one (by dsimp [t]; have h := run_height formed ok; omega)) formed ta tb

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
  | .etaLeft expose sorted child | .etaRight expose sorted child | .bothLambda expose sorted child => by
    exact ⟨none,none,child.analyze.covered.map fun proof => ⟨fun ctx => by
      obtain ⟨_,_,target⟩ := sorted
      obtain ⟨_,_,domain⟩ := (pi_parts (head_preserves ctx target expose)).1
      exact proof.down (.ext ctx domain)⟩⟩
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
#print axioms strictApplication
#print axioms Trace.direct_sound
#print axioms run_sound_through_two
end Omega.FormationTyping.RecursiveDecision
