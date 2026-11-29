import StrictProtocol
import DependentRules
import FunctionCertificate

namespace Omega.FormationTyping.CompiledStrict
open Omega.Dependent Omega.IndexTyping Omega.DriverFlow.StrictProgram

/-- Independently replay the operations for the represented local terms. The
    replay has its own fuel. The Rust phases still determine every returned
    handle and each successive state of the public comparison. -/
structure Bounds where
  steps : Nat
  depth : Nat
  rounds : Nat
  fuel : Nat

def agrees (x : Option (Tm n)) (y : Option (Tm n)) : Bool :=
  match x,y with
  | some a,some b => SpineInference.sameTerm a b
  | _,_ => false

private theorem agree {x y : Option (Tm n)} (ok : agrees x y = true) :
    ∃ t, x = some t ∧ y = some t := by
  cases x with
  | none => contradiction
  | some a =>
    cases y with
    | none => contradiction
    | some b =>
      obtain rfl := (SpineInference.term_equal a b).mp ok
      exact ⟨_,rfl,rfl⟩

private def infer (cfg : Bounds) (u : Nat) (Γ : Ctx n) (t : Tm n) :=
  (Ordinary.engine u (ConversionDecision.decision cfg.steps) cfg.depth Γ t cfg.fuel).map Prod.fst

private def head (cfg : Bounds) (t : Tm n) := (Head.run cfg.fuel t []).map Prod.fst

def sortTerm (tag : Bool × Level) : Tm n :=
  .univ (if tag.1 then .strict else .relevant) tag.2

def audit (raw : Phases S H Level) (read : H → Option (Tm n)) (cfg : Bounds)
    (u : Nat) (Γ : Ctx n) : Phases S H Level where
  infer s h := (raw.infer s h).filter fun (k,_) =>
    agrees ((read h).bind (infer cfg u Γ)) (read k)
  normalize s h :=
    let (m,r) := raw.normalize s h
    (m,r.filter fun k => agrees ((read h).bind (head cfg)) (read k))
  inspect s h := (raw.inspect s h).filter fun tag => agrees (some (sortTerm tag)) (read h)
  check s h k tag := (raw.check s h k tag).filter fun _ =>
    ((read h).bind fun t => (read k).bind fun T =>
      Certificate.checkType u cfg.steps cfg.depth cfg.rounds Γ t T cfg.fuel).isSome

private theorem kept {p : α → Bool} {x : Option α} (ok : x.filter p = some a) :
    x = some a ∧ p a = true := by
  cases x with
  | none => contradiction
  | some b =>
    simp only [Option.filter_some] at ok
    split at ok <;> simp_all

variable {H S : Type} {n : Nat} {read : H → Option (Tm n)} {Γ : Ctx n} {cfg : Bounds}

private theorem inferred {raw : Phases S H Level} (formed : Declarative.Formed u Γ)
    (original : read h = some t)
    (ok : (audit raw read cfg u Γ).infer s h = some (k,m)) :
    ∃ I, read k = some I ∧ Declarative.Derives u Γ t I ∧ Scoped u I := by
  obtain ⟨I,eq,kread⟩ := agree (kept ok).2
  rw [original] at eq
  simp only [Option.bind_some,infer,Option.map_eq_some_iff] at eq
  obtain ⟨⟨X,left⟩,run,rfl⟩ := eq
  have d := ConversionDecision.ordinary_engine_sound cfg.steps u cfg.depth Γ t cfg.fuel formed run
  exact ⟨_,kread,d.1,d.2.2⟩

private theorem normalized {raw : Phases S H Level} (original : read h = some t)
    (ok : (audit raw read cfg u Γ).normalize s h = (m,some k)) :
    ∃ v left, read k = some v ∧ Head.run cfg.fuel t [] = some (v,left) := by
  have out := congrArg Prod.snd ok
  obtain ⟨v,eq,kread⟩ := agree (kept out).2
  rw [original] at eq
  simp only [Option.bind_some,head,Option.map_eq_some_iff] at eq
  obtain ⟨⟨_,left⟩,run,rfl⟩ := eq
  exact ⟨_,left,kread,run⟩

private theorem checked {raw : Phases S H Level} (formed : Declarative.Formed u Γ)
    (subject : read h = some t) (target : read k = some T)
    (ok : (audit raw read cfg u Γ).check s h k tag = some m) :
    Declarative.Derives u Γ t T := by
  have pass := (kept ok).2
  simp only [subject,target,Option.bind_some,Option.isSome_iff_exists] at pass
  obtain ⟨left,ok⟩ := pass
  exact (Certificate.check_sound u cfg.steps cfg.depth cfg.rounds Γ t T cfg.fuel left formed ok).1

/-- The final strict sort is justified by inference on the caller's carrier
    and reductions of the returned type. Both operands checked at that exact
    carrier. The conclusion uses the calculus's typed strict rule. -/
theorem sound {raw : Phases S H Level} (formed : Declarative.Formed u Γ)
    (ap : read a = some x) (bp : read b = some y) (cp : read c = some P)
    (ok : strictRun (audit raw read cfg u Γ) start a b c = some (l,last)) :
    Declarative.Derives u Γ P (.univ .strict l) ∧
    DependentRules.Derivation u Γ (.conversion x y P) := by
  obtain ⟨i,_,saved,_,_,_,tag,_,_,h,inf,first,_,_,left,right,final,ins⟩ := (recorded ok).events
  obtain ⟨I,ri,typed,scope⟩ := inferred formed cp inf
  obtain ⟨V,_,rv,r₁⟩ := normalized ri first
  obtain ⟨W,_,rw',r₂⟩ := normalized rv final
  obtain ⟨X,shape,readout⟩ := agree (kept ins).2
  have hW : W = .univ .strict l := by simpa [sortTerm,← Option.some.inj shape] using Option.some.inj (rw'.symm.trans readout)
  subst W
  have carrier : Declarative.Derives u Γ P (.univ .strict l) :=
    .convert typed (.beta ((ParamAgreement.run_compatible r₁).trans (ParamAgreement.run_compatible r₂)))
      (.sort (head_scoped r₂ (head_scoped r₁ scope)))
  exact ⟨carrier,.strict (DependentRules.of_typing carrier)
    (DependentRules.of_typing (checked formed ap cp left)) (DependentRules.of_typing (checked formed bp cp right))⟩

private theorem raw_normalized {raw : Phases S H Level}
    (ok : (audit raw read cfg u Γ).normalize s h = (m,some k)) :
    raw.normalize s h = (m,some k) := by
  have st := congrArg Prod.fst ok
  have val := (kept (congrArg Prod.snd ok)).1
  exact Prod.ext st val

/-- Auditing a completed strict comparison retains the original public result
    on the raw operations, including the final arena and budget state. -/
theorem raw_public {raw : Phases S H Level} (next : Omega.DriverFlow.CompareProgram.Ops S H Unit R)
    (ok : strictRun (audit raw read cfg u Γ) start a b c = some (l,last)) :
    publicRun raw next start a b c = some (last,.ok (next.complete true)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,inf,first,second,inspect,left,right,final,ins⟩ := (recorded ok).events
  apply public_strict raw next (l := l)
  simp [strictRun,prepare,inspectType,(kept inf).1,raw_normalized first,raw_normalized second,
    (kept inspect).1,(kept left).1,(kept right).1,raw_normalized final,(kept ins).1]

#print axioms sound
#print axioms raw_public
end Omega.FormationTyping.CompiledStrict
