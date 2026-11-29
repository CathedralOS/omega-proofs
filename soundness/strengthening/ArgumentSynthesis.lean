import BinderWorld
import GrantComparison

namespace Omega.Strengthening.ArgumentSynthesis
open GlobalTerms Omega.Dependent Omega.FormationTyping Omega.IndexTyping Omega.Consistency
open Declarative SemanticTyping

structure Limits where
  steps : Nat
  depth : Nat
  comparison : Nat

-- Inference keeps the native result as well as its formation. In particular
-- substitution into a dependent codomain must preserve the latter for callers.
abbrev Result (u : Nat) (Γ : Dependent.Ctx n) (t I : Dependent.Tm n) := BinderWorld.Inferred u Γ t I

private theorem ordinary (formed : Declarative.Formed u Δ) (d : Derives u Δ t I) : Result u Δ t I := by
  obtain ⟨k,l,sort⟩ := regularity formed d
  have s := d.scope formed.scope
  exact ⟨.of_ordinary d,⟨k,l,.of_ordinary sort⟩,s.1,s.2⟩

private theorem useHead {v T H : Dependent.Tm n} {Δ : Dependent.Ctx n}
    (t : Typed u Δ v T) (red : Head.run fuel T [] = some (H,left)) : Typed u Δ v H :=
  .convert t (.core (.beta (ParamAgreement.run_compatible red)))

-- Each application records the function, its Pi exposure, the argument,
-- the inferred domain and its exposed universe, then the actual comparison.
-- Formation of the argument's native type comes from its own inference.
-- At a binder, ordinary domain inference supports contextual comparison in
-- the body. A contextually inferred domain supports ordinary body inference.
inductive Events (s : Sig) (u : Nat) (cfg : Limits) :
    {n : Nat} → (Δ : Dependent.Ctx n) → Values n → Dependent.Tm n → Dependent.Tm n → Nat → Nat → Prop where
  | basic : Ordinary.engine u (ConversionDecision.decision cfg.steps) cfg.depth Δ t start = some (I,last) →
      Events s u cfg Δ g t I start last
  | var (i : Fin n) : Events s u cfg Δ g (.var i) (Δ.get i) f f
  | name : s i = some d → Events s u cfg Δ g (g i) (closed g d.ty) f f
  | sort : l.Scoped u → Events s u cfg Δ g (.univ k l) (.univ .relevant (.next l)) f f
  | pi : Ordinary.engine u (ConversionDecision.decision cfg.steps) cfg.depth Δ A start = some (X,a) →
      Head.run a X [] = some (.univ ka i,b) →
      Events s u cfg (.ext Δ A) (Dependent.wk ∘ g) B Y b c → Head.run c Y [] = some (.univ kb j,last) →
      Events s u cfg Δ g (.pi A B) (.univ kb (.join i j)) start last
  | lam : Ordinary.engine u (ConversionDecision.decision cfg.steps) cfg.depth Δ A start = some (X,a) →
      Head.run a X [] = some (.univ ka i,b) →
      Events s u cfg (.ext Δ A) (Dependent.wk ∘ g) t B b last →
      Events s u cfg Δ g (.lam A t) (.pi A B) start last
  | piUnder : Events s u cfg Δ g A X start a → Head.run a X [] = some (.univ ka i,b) →
      Ordinary.engine u (ConversionDecision.decision cfg.steps) cfg.depth (.ext Δ A) B b = some (Y,c) →
      Head.run c Y [] = some (.univ kb j,last) →
      Events s u cfg Δ g (.pi A B) (.univ kb (.join i j)) start last
  | lamUnder : Events s u cfg Δ g A X start a → Head.run a X [] = some (.univ ka i,b) →
      Ordinary.engine u (ConversionDecision.decision cfg.steps) cfg.depth (.ext Δ A) t b = some (B,last) →
      Events s u cfg Δ g (.lam A t) (.pi A B) start last
  | app : Events s u cfg Δ g f F start a → Head.run a F [] = some (.pi A B,b) →
      Events s u cfg Δ g x C b c → Events s u cfg Δ g A X c d →
      Head.run d X [] = some (.univ k l,e) →
      RecursiveDecision.run u cfg.steps cfg.depth cfg.comparison Δ C A (.univ k l) e = some (true,last) →
      Events s u cfg Δ g (.app f x) (Dependent.plug x B) start last
  | level : Events s u cfg Δ g t (.univ k l) start last → j.Scoped u → (∀ ρ, FormationLevels.denote ρ l = FormationLevels.denote ρ j) →
      Events s u cfg Δ g t (.univ k j) start last

private theorem ordinaryDomain (ctx : Declarative.Formed u Γ)
    (src : Ordinary.engine u (ConversionDecision.decision steps) depth Γ A fuel = some (X,next))
    (head : Head.run next X [] = some (.univ k l,left)) : Derives u Γ A (.univ k l) := by
  have domain := (ConversionDecision.ordinary_engine_sound steps u depth _ _ _ ctx src).1
  exact Declarative.at_exposed_type ctx domain head

private theorem product (a : Result u Γ A X) (d : Head.run b X [] = some (.univ ka i,c))
    (r : Result u (.ext Γ A) B Y) (e : Head.run f Y [] = some (.univ kb j,g)) :
    Result u Γ (.pi A B) (.univ kb (.join i j)) :=
  let scope : (Level.join i j).Scoped u := ⟨head_scoped d a.resultScope,head_scoped e r.resultScope⟩
  ⟨.pi (useHead a.typed d) (useHead r.typed e),⟨_,_,.sort scope⟩,⟨a.subjectScope,r.subjectScope⟩,scope⟩

private theorem lambda (a : Result u Γ A X) (d : Head.run b X [] = some (.univ ka i,c))
    (r : Result u (.ext Γ A) t B) : Result u Γ (.lam A t) (.pi A B) := by
  obtain ⟨_,_,sort⟩ := r.sorted
  have dom := useHead a.typed d
  exact ⟨.lam dom sort r.typed,⟨_,_,.pi dom sort⟩,⟨a.subjectScope,r.subjectScope⟩,a.subjectScope,r.resultScope⟩

theorem replay (events : Events s u cfg Δ g t I start last) (world : Realizes u Δ s g)
    (ctx : Declarative.Formed u Δ) : Result u Δ t I := by
  induction events with
  | basic ok => exact ordinary ctx (ConversionDecision.ordinary_engine_sound _ _ _ _ _ _ ctx ok).1
  | var i => exact ordinary ctx (.var i)
  | name row => exact ordinary ctx (world.typed _ _ row)
  | sort levelScoped => exact ordinary ctx (.sort levelScoped)
  | pi src domain _ codomain ib =>
    have a := (ConversionDecision.ordinary_engine_sound _ _ _ _ _ _ ctx src).1
    exact product (ordinary ctx a) domain (ib (world.wk _) (.ext ctx (ordinaryDomain ctx src domain))) codomain
  | lam src domain _ ib =>
    have a := (ConversionDecision.ordinary_engine_sound _ _ _ _ _ _ ctx src).1
    exact lambda (ordinary ctx a) domain (ib (world.wk _) (.ext ctx (ordinaryDomain ctx src domain)))
  | piUnder _ domain body codomain ia =>
    have a := ia world ctx
    have scope := (BinderWorld.Locals.ordinary ctx).extend (useHead a.typed domain) a.subjectScope
    exact product a domain (BinderWorld.ordinary_engine _ _ _ scope body) codomain
  | lamUnder _ domain body ia =>
    have a := ia world ctx
    have scope := (BinderWorld.Locals.ordinary ctx).extend (useHead a.typed domain) a.subjectScope
    exact lambda a domain (BinderWorld.ordinary_engine _ _ _ scope body)
  | app _ expose _ _ domain compare ifn ix idom =>
    have fn := ifn world ctx
    have arg := ix world ctx
    have A := useHead (idom world ctx).typed domain
    obtain ⟨_,_,C⟩ := arg.sorted
    have change := SemanticComparison.change_at_native_sort ctx C A compare
    have value := Typed.convert arg.typed change
    obtain ⟨_,_,sF⟩ := fn.sorted
    obtain ⟨k,l,B⟩ := BinderWorld.pi_codomain (SemanticTyping.reduce_head expose sF)
    have piScope := head_scoped expose fn.resultScope
    exact ⟨.app (useHead fn.typed expose) value,⟨k,l,B.substitute (single value)⟩,
      ⟨fn.subjectScope,arg.subjectScope⟩, scoped_sub _ (Dependent.one _) piScope.2 (Fin.cases arg.subjectScope (fun _ => trivial))⟩
  | level _ levelScoped eq ih =>
    have h := ih world ctx
    exact ⟨.convert h.typed (.core (.level eq)),⟨_,_,.sort levelScoped⟩,h.subjectScope,levelScoped⟩

-- The driver returns a substitution in the source graph. Its scoped term
-- agrees with substitution after the authorized globals and locals are mapped.
theorem source_application {A F C : Strengthening.Tm n} {B : Strengthening.Tm (n+1)}
    {fn arg : Strengthening.Tm n} {Δ : Dependent.Ctx m} {g : Values m} {v : Fin n → Dependent.Tm m}
    (world : Realizes u Δ s g) (ctx : Declarative.Formed u Δ)
    (function : Events s u cfg Δ g (lower g v fn) (lower g v F) start a)
    (head : Head.run a (lower g v F) [] = some (lower g v (.pi A B),b))
    (argument : Events s u cfg Δ g (lower g v arg) (lower g v C) b c)
    (domain : Events s u cfg Δ g (lower g v A) X c d) (sort : Head.run d X [] = some (.univ k l,e))
    (comparison : RecursiveDecision.run u cfg.steps cfg.depth cfg.comparison Δ
      (lower g v C) (lower g v A) (.univ k l) e = some (true,last)) :
    Result u Δ (lower g v (.app fn arg)) (lower g v (Strengthening.plug arg B)) := by
  rw [lower_plug]
  exact replay (.app function head argument domain sort comparison) world ctx

open ArenaGrants StoredGraph OrdinaryWire in
theorem wire_synthesis {x : Input} {r : Reconstructed} (layout : b = bytes x)
    (allowed : (scan b).bind (fun raw => authorized raw wfuel grants) = some (r,found))
    (wf : GoodSig (signature r.graph)) (goal : Checks (signature r.graph) .empty r.expected (.univ level))
    (u : Nat) :
    let s := signature r.graph
    let q := restrict s (Needed s .empty r.witness r.expected)
    ∃ w : Telescope u q r.graph.declarations.length,
      (∀ i, w.name i ∈ grants) ∧ Declarative.Formed u w.ctx ∧ Realizes u w.ctx q w.values ∧
      ∀ cfg I start middle last,
        Events q u cfg w.ctx w.values (closed w.values r.witness) I start middle →
        RecursiveDecision.run u cfg.steps cfg.depth cfg.comparison w.ctx I (closed w.values r.expected)
          (.univ .relevant (.lit level)) middle = some (true,last) →
        Typed u w.ctx (closed w.values r.witness) (closed w.values r.expected) := by
  obtain ⟨_,done,policy⟩ := authorized_parts (authorized_from_wire layout allowed)
  unfold grantsUsed at done
  obtain ⟨visited,_,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  have permit := report_authorizes (Γ := .empty) (signature_agrees r.allRows) (handles := []) Paired.nil
    (read_exact.mp r.witnessRead) (read_exact.mp r.expectedRead) (completed_report visited.property) policy
  obtain ⟨w,p,Θ,g,v,auth,ext,formed,world,_,sorted⟩ :=
    authorized_context (signature_bounded _) wf GoodCtx.empty goal permit u
  cases ext
  refine ⟨w,auth,formed,world,?_⟩
  intro cfg I start middle last trace comparison
  have inferred := replay trace world formed
  obtain ⟨_,_,native⟩ := inferred.sorted
  exact .convert inferred.typed (SemanticComparison.change_at_native_sort formed native (.of_ordinary sorted) comparison)

#print axioms source_application
#print axioms replay
#print axioms wire_synthesis
end Omega.Strengthening.ArgumentSynthesis
