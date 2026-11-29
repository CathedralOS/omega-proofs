import ArgumentSynthesis
namespace Omega.Strengthening.ArgumentSynthesis.Example
open GlobalTerms Omega.FormationTyping Omega.IndexTyping Omega.Dependent Omega.Consistency
open Declarative SemanticTyping

-- Under A, f, g, F and p : F f, bind h : F (λx. f x) → F f.
-- Finally q : F g supplies a different function at the innermost argument.
private abbrev U : Dependent.Tm n := .univ .relevant (.lit 0)
private abbrev A₁ : Dependent.Ctx 1 := .ext .empty U
private abbrev A₂ : Dependent.Ctx 2 := .ext A₁ (.pi (.var 0) (.var 1))
private abbrev A₃ : Dependent.Ctx 3 := .ext A₂ (.pi (.var 1) (.var 2))
private abbrev A₄ : Dependent.Ctx 4 := .ext A₃ (.pi (.pi (.var 2) (.var 3)) U)
private abbrev A₅ : Dependent.Ctx 5 := .ext A₄ (.app (.var 0) (.var 2))
private abbrev A₆ : Dependent.Ctx 6 := .ext A₅
  (.pi (.app (.var 1) (.lam (.var 4) (.app (.var 4) (.var 0)))) (.app (.var 2) (.var 4)))
private abbrev Δ : Dependent.Ctx 7 := .ext A₆ (.app (.var 2) (.var 3))
private abbrev actual : Dependent.Tm 7 := .app (.var 3) (.var 5)
private abbrev other : Dependent.Tm 7 := .app (.var 3) (.var 4)
private abbrev domain : Dependent.Tm 7 := .app (.var 3) (.lam (.var 6) (.app (.var 6) (.var 0)))
private abbrev cfg : Limits := ⟨32,32,32⟩
private abbrev s : Sig := fun _ => none
private abbrev globals : Values 7 := fun _ => U
private abbrev E := Events s 0 cfg Δ globals

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem extension (formed : Declarative.Formed 0 Γ)
    (ok : Certificate.checkType 0 32 32 32 Γ A (.univ .relevant (.lit l)) 128 = some fuel) :
    Declarative.Formed 0 (.ext Γ A) :=
  .ext formed (Certificate.check_sound _ _ _ _ _ _ _ _ _ formed ok).1

private theorem formedContext : Declarative.Formed 0 Δ := by
  apply extension (l:=0) (fuel:=128)
  · apply extension (l:=0) (fuel:=128)
    · apply extension (l:=0) (fuel:=128)
      · apply extension (l:=1) (fuel:=128)
        · apply extension (l:=0) (fuel:=128)
          · apply extension (l:=0) (fuel:=128)
            · exact extension (l:=1) (fuel:=128) .empty (by rfl)
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

private theorem layer {x : Dependent.Tm 7} (child : E x actual 128 128) :
    E (.app (.var 1) x) actual 128 128 := by
  have h : E (.app (.var 1) x) (Dependent.plug x (Dependent.wk actual)) 128 128 :=
    .app (A:=domain) (B:=Dependent.wk actual) (k:=.relevant) (l:=.lit 0)
      (Events.var 1) (by rfl) child
      (.basic (I:=U) (by rfl)) (by rfl)
      (by rfl)
  simpa only [Dependent.plug_wk] using h

theorem nested_typed : Typed 0 Δ (.app (.var 1) (.app (.var 1) (.var 2))) actual := by
  have trace := layer (layer (.var 2))
  have world : Realizes 0 Δ s globals := by
    constructor
    · intro _ _ _ hit; cases hit
    · intro _ _ hit; cases hit
  exact (replay trace world formedContext).typed

theorem different_function_refused :
    RecursiveDecision.run 0 32 32 32 Δ other domain U 128 = some (false,128) := by rfl

theorem ordinary_inference_stops :
    Ordinary.engine 0 (ConversionDecision.decision 32) 32 Δ (.app (.var 1) (.app (.var 1) (.var 2))) 128 = none := by rfl

-- The old source judgment itself cannot synthesize the nested application:
-- the two indices at its inner argument are distinct beta/delta normal forms.
private def isLambda : Strengthening.Tm n → Bool
  | .lam _ _ => true
  | _ => false

private def normal : Strengthening.Tm n → Bool
  | .const _ => false
  | .var _ | .univ _ => true
  | .pi a b | .lam a b => normal a && normal b
  | .app f a => !isLambda f && normal f && normal a

private theorem redex (step : Step s t y) : normal t = false := by
  induction step <;> simp_all [normal,isLambda]

private theorem fixed (nf : normal t = true) (steps : Steps s t y) : y = t := by
  cases steps with
  | refl => rfl
  | cons step _ => simp [redex step] at nf

private abbrev src : Strengthening.Ctx 7 :=
  .ext (.ext (.ext (.ext (.ext (.ext (.ext .empty (.univ 0))
    (.pi (.var 0) (.var 1))) (.pi (.var 1) (.var 2)))
    (.pi (.pi (.var 2) (.var 3)) (.univ 0))) (.app (.var 0) (.var 2)))
    (.pi (.app (.var 1) (.lam (.var 4) (.app (.var 4) (.var 0)))) (.app (.var 2) (.var 4))))
    (.app (.var 2) (.var 3))

theorem no_ordinary_synthesis (I : Strengthening.Tm 7) :
    ¬ Synth s src (.app (.var 1) (.app (.var 1) (.var 2))) I := by
  intro witness
  cases witness with
  | app _ _ inner _ =>
    cases inner with
    | app fn expose arg compare =>
      cases fn
      cases arg
      have head := fixed (by rfl) expose
      cases head
      obtain ⟨z,left,right⟩ := compare
      have same := (fixed (by rfl) left).symm.trans (fixed (by rfl) right)
      cases same

-- A successful comparison at a universe need not establish that the two
-- input terms inhabit that universe. In particular U₀ cannot type itself.
theorem equal_universes_do_not_imply_membership :
    RecursiveDecision.run 0 32 32 32 .empty U U U 128 = some (true,128) ∧
    Typed 0 .empty U (.univ .relevant (.next (.lit 0))) ∧ ¬ Typed 0 .empty U U := by
  refine ⟨rfl,.sort (by trivial),?_⟩
  intro d
  have env : Envs (fun _ => 0) .empty (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) := .empty
  obtain ⟨_,code⟩ := at_universe.mp (d.interpret _ env)
  have impossible := (universe_shape code).2.2.2
  exact (Nat.lt_irrefl 0) impossible

-- Closed level syntax can have a different shape with the same rank. The
-- actual argument typing carries its native sort into the comparison.
theorem level_representations :
    (.next (.lit 0) : Level) ≠ .lit 1 ∧
    (∀ ρ, FormationLevels.denote ρ (.next (.lit 0)) = FormationLevels.denote ρ (.lit 1)) ∧
    Change (.empty : Dependent.Ctx 0) U U := by
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro clash
    cases clash
  apply SemanticComparison.change_at_native_sort (u:=0) (R:=.univ .relevant (.lit 1))
    (steps:=32) (inferDepth:=32) (depth:=32) (k:=.relevant) (l:=.lit 1) (fuel:=128) (left:=128) .empty
  · exact Typed.sort (by trivial)
  · exact .convert (.sort (by trivial)) (.core (.level (fun _ => rfl)))
  · rfl

-- The family constructor H accepts F(λx. f x) and returns a type. Its
-- argument p has native type F(f). The new binder therefore needs eta merely
-- to establish that its annotation H(p) is a type.
private abbrev familyCtx : Dependent.Ctx 8 := .ext Δ (.pi domain U)
private abbrev annotation : Dependent.Tm 8 := .app (.var 0) (.var 3)
private abbrev inputs : Values 8 := fun _ => U
private theorem familyFormed : Declarative.Formed 0 familyCtx :=
  extension (l:=1) (fuel:=128) formedContext (by rfl)
private theorem familyWorld : Realizes 0 familyCtx s inputs := by
  constructor
  · intro _ _ _ row; cases row
  · intro _ _ row; cases row

private theorem annotated : Events s 0 cfg familyCtx inputs annotation U 128 128 := by
  exact .app (A:=Dependent.wk domain) (B:=U) (k:=.relevant) (l:=.lit 0)
    (.var 0) (by rfl) (.var 3) (.basic (I:=U) (by rfl)) (by rfl) (by rfl)

theorem lambda_with_eta_body :
    Typed 0 Δ (.lam (.pi domain U) annotation) (.pi (.pi domain U) U) := by
  have trace := Events.lam (s:=s) (u:=0) (cfg:=cfg) (Δ:=Δ) (g:=globals)
    (A:=.pi domain U) (X:=.univ .relevant (.lit 1)) (ka:=.relevant) (i:=.lit 1)
    (start:=128) (a:=128) (by rfl) (by rfl) annotated
  have world : Realizes 0 Δ s globals := by
    constructor
    · intro _ _ _ row; cases row
    · intro _ _ row; cases row
  exact (replay trace world formedContext).typed

theorem lambda_over_eta_annotation :
    Typed 0 familyCtx (.lam annotation (.var 0)) (.pi annotation (Dependent.wk annotation)) := by
  have trace := Events.lamUnder (s:=s) (ka:=.relevant) (i:=.lit 0) annotated (by rfl)
    (t:=.var 0) (B:=Dependent.wk annotation) (last:=128) (by rfl)
  exact (replay trace familyWorld familyFormed).typed

theorem pi_over_eta_annotation :
    Typed 0 familyCtx (.pi annotation U) (.univ .relevant (.join (.lit 0) (.lit 1))) := by
  have trace := Events.piUnder (s:=s) (ka:=.relevant) (i:=.lit 0) annotated (by rfl)
    (B:=U) (Y:=.univ .relevant (.lit 1)) (c:=128) (by rfl)
    (kb:=.relevant) (j:=.lit 1) (last:=128) (by rfl)
  exact (replay trace familyWorld familyFormed).typed

private def rigid : Dependent.Tm n → Bool
  | .var _ => true
  | .lam a b => rigid a && rigid b
  | .app (.var _) a => rigid a
  | _ => false

private theorem no_rewrite (p : PiEquality.Parallel t z) (h : rigid t = true) : z = t := by
  induction p with
  | var => rfl
  | univ | pi | contract => contradiction
  | lam _ _ da db =>
    simp only [rigid,Bool.and_eq_true] at h
    rw [da h.1,db h.2]
  | app f a df da =>
    cases f with
    | var => simp only [rigid] at h; rw [da h]
    | univ | pi | lam | app | contract => contradiction

private theorem stable {t z : Dependent.Tm n} (h : rigid t = true) (p : PiEquality.Steps t z) : z = t := by
  induction p with
  | refl => rfl
  | cons step _ ih => cases no_rewrite step h; exact ih h

theorem no_ordinary_formation (k : Kind) (l : Level) :
    ¬ Declarative.Derives 0 familyCtx annotation (.univ k l) := by
  intro typed
  obtain ⟨A,B,fn,arg,_⟩ := Declarative.application_origin typed
  have domainEq := (PiEquality.pi_injective (type_unique (Derives.var 0) fn)).1
  have inputsEq := (type_unique (Derives.var 3) arg).trans domainEq.symm
  obtain ⟨common,a,b⟩ := PiEquality.equal_join inputsEq
  have clash := (stable (by rfl) a).symm.trans (stable (by rfl) b)
  cases clash

theorem no_ordinary_binder_context : ¬ Declarative.Formed 0 (.ext familyCtx annotation) := by
  intro ctx
  cases ctx with
  | ext _ d => exact no_ordinary_formation _ _ d

-- The inner type formation in λ z : H(p). H(p) needs eta again. Its
-- physical comparison can succeed even though the ordinary trace extractor
-- cannot receive the required Formed argument. Weakening independently
-- establishes typing for this concrete body.
theorem eta_beneath_eta_annotation :
    Typed 0 (.ext familyCtx annotation) (Dependent.wk annotation) U ∧
    RecursiveDecision.run 0 32 32 32 (.ext familyCtx annotation)
      (Dependent.wk (Dependent.wk actual)) (Dependent.wk (Dependent.wk domain)) U 128 = some (true,128) ∧
    Ordinary.engine 0 (ConversionDecision.decision 32) 32 (.ext familyCtx annotation)
      (Dependent.wk annotation) 128 = none ∧ ¬ Declarative.Formed 0 (.ext familyCtx annotation) :=
  ⟨(replay annotated familyWorld familyFormed).typed.weaken annotation,rfl,rfl,no_ordinary_binder_context⟩

#print axioms eta_beneath_eta_annotation
#print axioms lambda_with_eta_body
#print axioms lambda_over_eta_annotation
#print axioms pi_over_eta_annotation
#print axioms no_ordinary_formation
#print axioms no_ordinary_binder_context

#print axioms equal_universes_do_not_imply_membership
#print axioms level_representations
#print axioms no_ordinary_synthesis
#print axioms nested_typed
#print axioms different_function_refused
#print axioms ordinary_inference_stops
end Omega.Strengthening.ArgumentSynthesis.Example
