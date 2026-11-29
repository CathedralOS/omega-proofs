import GrantComparison

namespace Omega.Strengthening.ArgumentSynthesis
open GlobalTerms Omega.Dependent Omega.FormationTyping Omega.IndexTyping Omega.Consistency
open Declarative SemanticTyping

structure Limits where
  steps : Nat
  depth : Nat
  comparison : Nat
  rounds : Nat

-- Inference keeps the native result as well as its formation. In particular
-- substitution into a dependent codomain must preserve the latter for callers.
structure Result (u : Nat) (Δ : Dependent.Ctx m) (t I : Dependent.Tm m) : Prop where
  typed : Typed u Δ t I
  sorted : ∃ k l, Typed u Δ I (.univ k l)

private theorem ordinary (formed : Declarative.Formed u Δ) (d : Derives u Δ t I) : Result u Δ t I := by
  obtain ⟨k,l,sort⟩ := regularity formed d
  exact ⟨.of_ordinary d,k,l,.of_ordinary sort⟩

private def Parts (u : Nat) (Δ : Dependent.Ctx n) : Dependent.Tm n → Prop
  | .pi A B => ∃ k l, Typed u (.ext Δ A) B (.univ k l)
  | _ => True

private theorem parts (d : Typed u Δ t T) : Parts u Δ t := by
  induction d with
  | pi _ cod _ _ => exact ⟨_,_,cod⟩
  | convert _ _ ih => exact ih
  | var | app | sort | lam => trivial

private theorem useHead {v T H : Dependent.Tm n} {Δ : Dependent.Ctx n}
    (t : Typed u Δ v T) (red : Head.run fuel T [] = some (H,left)) : Typed u Δ v H :=
  .convert t (.core (.beta (ParamAgreement.run_compatible red)))

-- Each application records the function, its Pi exposure, the argument,
-- the inferred domain and its exposed universe, then the actual comparison.
-- The auxiliary argument-type formation derivation has its own fuel; it
-- establishes a metatheory premise and consumes none of the caller's fuel.
inductive Events (s : Sig) (u : Nat) (cfg : Limits) :
    {n : Nat} → (Δ : Dependent.Ctx n) → Values n → Dependent.Tm n → Dependent.Tm n → Nat → Nat → Prop where
  | basic : Ordinary.engine u (ConversionDecision.decision cfg.steps) cfg.depth Δ t start = some (I,last) →
      Events s u cfg Δ g t I start last
  | var (i : Fin n) : Events s u cfg Δ g (.var i) (Δ.get i) f f
  | name : s i = some d → Events s u cfg Δ g (g i) (closed g d.ty) f f
  | sort : l.Scoped u → Events s u cfg Δ g (.univ k l) (.univ .relevant (.next l)) f f
  | pi : Events s u cfg Δ g A X start a → Head.run a X [] = some (.univ ka i,b) →
      Certificate.checkType u cfg.steps cfg.depth cfg.rounds Δ A (.univ ka i) aux = some checked →
      Events s u cfg (.ext Δ A) (Dependent.wk ∘ g) B Y b c → Head.run c Y [] = some (.univ kb j,last) →
      i.Scoped u → j.Scoped u → Events s u cfg Δ g (.pi A B) (.univ kb (.join i j)) start last
  | lam : Events s u cfg Δ g A X start a → Head.run a X [] = some (.univ ka i,b) →
      Certificate.checkType u cfg.steps cfg.depth cfg.rounds Δ A (.univ ka i) aux = some checked →
      Events s u cfg (.ext Δ A) (Dependent.wk ∘ g) t B b last →
      Events s u cfg Δ g (.lam A t) (.pi A B) start last
  | app : Events s u cfg Δ g f F start a → Head.run a F [] = some (.pi A B,b) →
      Events s u cfg Δ g x C b c → Events s u cfg Δ g A X c d →
      Head.run d X [] = some (.univ k l,e) →
      Events s u cfg Δ g C S aux r → Head.run r S [] = some (.univ k l,checked) →
      RecursiveDecision.run u cfg.steps cfg.depth cfg.comparison Δ C A (.univ k l) e = some (true,last) →
      Events s u cfg Δ g (.app f x) (Dependent.plug x B) start last
  | level : Events s u cfg Δ g t (.univ k l) start last → j.Scoped u → (∀ ρ, FormationLevels.denote ρ l = FormationLevels.denote ρ j) →
      Events s u cfg Δ g t (.univ k j) start last

theorem replay (events : Events s u cfg Δ g t I start last) (world : Realizes u Δ s g)
    (ctx : Declarative.Formed u Δ) : Result u Δ t I := by
  induction events with
  | basic ok => exact ordinary ctx (ConversionDecision.ordinary_engine_sound _ _ _ _ _ _ ctx ok).1
  | var i => exact ordinary ctx (.var i)
  | name row => exact ordinary ctx (world.typed _ _ row)
  | sort levelScoped => exact ordinary ctx (.sort levelScoped)
  | pi _ domain checked _ codomain si sj ia ib =>
    have A := useHead (ia world ctx).typed domain
    have ann := (Certificate.check_sound _ _ _ _ _ _ _ _ _ ctx checked).1
    have B := useHead (ib (world.wk _) (.ext ctx ann)).typed codomain
    exact ⟨.pi A B,_,_,.sort ⟨si,sj⟩⟩
  | lam _ domain checked _ ia it =>
    have A := useHead (ia world ctx).typed domain
    have ann := (Certificate.check_sound _ _ _ _ _ _ _ _ _ ctx checked).1
    have t := it (world.wk _) (.ext ctx ann)
    obtain ⟨_,_,B⟩ := t.sorted
    exact ⟨.lam A B t.typed,_,_,.pi A B⟩
  | app _ expose _ _ domain _ shared compare ifn ix idom iC =>
    have fn := ifn world ctx
    have arg := ix world ctx
    have A := useHead (idom world ctx).typed domain
    have C := useHead (iC world ctx).typed shared
    have change := SemanticComparison.change_at_sort ctx C A compare
    have value := Typed.convert arg.typed change
    obtain ⟨_,_,sF⟩ := fn.sorted
    obtain ⟨k,l,B⟩ := parts (SemanticTyping.reduce_head expose sF)
    exact ⟨.app (useHead fn.typed expose) value,k,l,B.substitute (single value)⟩
  | level _ levelScoped eq ih =>
    have h := ih world ctx
    exact ⟨.convert h.typed (.core (.level eq)), _, _, .sort levelScoped⟩

-- The driver returns a substitution in the source graph. Its scoped term
-- agrees with substitution after the authorized globals and locals are mapped.
theorem source_application {A F C : Strengthening.Tm n} {B : Strengthening.Tm (n+1)}
    {fn arg : Strengthening.Tm n} {Δ : Dependent.Ctx m} {g : Values m} {v : Fin n → Dependent.Tm m}
    (world : Realizes u Δ s g) (ctx : Declarative.Formed u Δ)
    (function : Events s u cfg Δ g (lower g v fn) (lower g v F) start a)
    (head : Head.run a (lower g v F) [] = some (lower g v (.pi A B),b))
    (argument : Events s u cfg Δ g (lower g v arg) (lower g v C) b c)
    (domain : Events s u cfg Δ g (lower g v A) X c d) (sort : Head.run d X [] = some (.univ k l,e))
    (actual : Events s u cfg Δ g (lower g v C) S aux next)
    (shared : Head.run next S [] = some (.univ k l,checked))
    (comparison : RecursiveDecision.run u cfg.steps cfg.depth cfg.comparison Δ
      (lower g v C) (lower g v A) (.univ k l) e = some (true,last)) :
    Result u Δ (lower g v (.app fn arg)) (lower g v (Strengthening.plug arg B)) := by
  rw [lower_plug]
  exact replay (.app function head argument domain sort actual shared comparison) world ctx

open ArenaGrants StoredGraph OrdinaryWire in
theorem wire_synthesis {x : Input} {r : Reconstructed} (layout : b = bytes x)
    (allowed : (scan b).bind (fun raw => authorized raw wfuel grants) = some (r,found))
    (wf : GoodSig (signature r.graph)) (goal : Checks (signature r.graph) .empty r.expected (.univ level))
    (u : Nat) :
    let s := signature r.graph
    let q := restrict s (Needed s .empty r.witness r.expected)
    ∃ w : Telescope u q r.graph.declarations.length,
      (∀ i, w.name i ∈ grants) ∧ Declarative.Formed u w.ctx ∧ Realizes u w.ctx q w.values ∧
      ∀ cfg I S start middle last aux next,
        Events q u cfg w.ctx w.values (closed w.values r.witness) I start middle →
        Events q u cfg w.ctx w.values I S aux next →
        ∀ afterSort, Head.run next S [] = some (.univ .relevant (.lit level),afterSort) →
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
  intro cfg I S start middle last aux next trace typeTrace afterSort atSort comparison
  exact .convert (replay trace world formed).typed (SemanticComparison.change_at_sort formed
    (useHead (replay typeTrace world formed).typed atSort) (.of_ordinary sorted) comparison)

#print axioms source_application
#print axioms replay
#print axioms wire_synthesis
end Omega.Strengthening.ArgumentSynthesis
