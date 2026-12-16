import PsiCliRust

namespace Omega.Synchronization.Compiler.CliInvocation
open Hosted Hosted.Link Serial CliPreflight CliRust

-- The serial host checks the installed projection, then reconstructs
-- bodies from the requested module. In this profile there is one entry,
-- no computed calls and no support for a global row. This predicate
-- contains no preflight ticket, trace, VM manifest or reference table.
def prepare (v : View) (live : Nat → Bool) : Bool :=
  let a := v.installation
  decide (a.bytes.size ≠ 0 ∧ a.entry = 1 ∧ a.descriptors = []) &&
    Hosted.check reviewed a live &&
    supported v.offers v.bindings && linked (v.code.map Control.inventory) v.bindings a &&
    ExitLinks.check v.code v.bindings v.requirements v.exits

def code (v : View) := Control.link v.bindings v.code

-- Absence of capture has no start. The same invocation retains its
-- instance on resume and on every cache miss. Neither constructor takes
-- a proof of admission. A step can choose any validated translation.
inductive Run (selector : ByteArray) (actual : Option View) (live : Nat → Bool)
    (env : Environment) : Cursor.Config → Prop where
  | start {v} : actual = some v → prepare v live = true →
      Run selector actual live env (Cursor.initial (code v) v.installation.entry)
  | next {v s u site state} : Run selector actual live env s → actual = some v →
      Cursor.Permitted env v.installation.bodies s u →
      RustCursor.step selector (code v) site u s = some state →
      Run selector actual live env state

variable {selector : ByteArray} {actual : Option View} {live : Nat → Bool}
    {env : Environment} {s : Cursor.Config} {v : View}

theorem forced (run : Run selector actual live env s) :
    ∃ v, actual = some v ∧ v.requirements = v.exits ∧
      Mandatory.launch ⟨v.installation.bytes,1⟩ (v.code.map Control.inventory)
        v.offers [] v.bindings (some v.installation) live = some v.installation := by
  induction run with
  | start same ok =>
    simp only [prepare,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨size,entry,catalog⟩,rows⟩,offers⟩,links⟩,exits⟩ := ok
    refine ⟨_,same,(ExitLinks.exact_links exits).1,Mandatory.launch_iff.mpr ⟨rfl,size,?_⟩⟩
    simp [Gate.replay,certified,Hosted.Link.admit,install,Hosted.prepare,entry,catalog,
      rows,offers,links]
  | next _ _ _ _ ih => exact ih

-- Identify the remaining implementation contract precisely. The receiver
-- must deliver this publication. Projection and installation must use its
-- code, candidates, exit declarations and the approved provider choices.
-- Do not assume entry, live set, rows, calls, captured exits, admissibility
-- or the absence of a blocked state.
variable {src pub lock pin} {t : Ticket src pub lock pin} {inputs : CliInputs.Sources}

def Realizes (t : Ticket src pub lock pin) (v : View) : Prop :=
  v.installation.bytes = pub ∧ v.code = t.program.code ∧
  v.offers = t.program.offers ∧ v.requirements = t.links ∧ v.bindings = t.plan.table

-- Keep only the ordered keys and non-guest part of the host contract.
-- Reconstruct *all* guest methods from the approved executable at once.
-- No individual guest target is an input to the remaining comparison.
def receiver (t : Ticket src pub lock pin) (v : View) : Bool :=
  decide (v.installation.bytes = pub ∧ v.code = t.program.code ∧
    v.offers = t.program.offers ∧ v.requirements = t.links ∧
    CliSelection.localPlan v.bindings = CliSelection.localPlan t.plan.table) &&
  CliSelection.check pub t.program.candidates v.bindings

theorem realizes_iff : receiver t v = true ↔ Realizes t v := by
  simp only [receiver,Bool.and_eq_true,decide_eq_true_eq,Realizes]
  constructor
  · rintro ⟨⟨image,program,offers,exits,other⟩,checked⟩
    exact ⟨image,program,offers,exits,CliSelection.unique checked t.supplied other⟩
  · rintro ⟨image,program,offers,exits,same⟩
    rw [same]
    exact ⟨⟨image,program,offers,exits,rfl⟩,t.supplied⟩

theorem admission (sources : CliInputs.check inputs = true) (matchesHost : Realizes t v)
    (run : Run inputs.selector (some v) live env s) :
    CliRust.admit t inputs (some v) = true := by
  obtain ⟨a,same,exits,issued⟩ := forced run
  cases Option.some.inj same
  obtain ⟨_,_,_,entry,desc,bodies,_⟩ := Mandatory.deadlock_free issued env
  obtain ⟨image,ms,offers,declared,bindings⟩ := matchesHost
  have cursor := (CliInputs.exact sources).2.2.2.2.2.1
  simp only [CliRust.admit,sources,Option.any_some,CliRust.check,cursor,Bool.true_and]
  simp only [matchesPlan,decide_eq_true_eq]
  exact ⟨bindings,offers,declared,exits.symm.trans declared,entry.symm,desc.symm,image,ms,
    by rw [bodies,bindings,ms]; rfl⟩

theorem refines (run : Run selector (some (expected t)) live env s) :
    RustCursor.Reach selector t.cert env t.code s := by
  induction run with
  | start same _ =>
    cases Option.some.inj same
    exact .start t.ready
  | next _ same permitted advanced ih =>
    cases Option.some.inj same
    exact .next ih permitted advanced

-- Check the converse as well. Every independent ticket yields a
-- nonempty guard-accepted execution and every verified path can be run.
theorem enabled (t : Ticket src pub lock pin) :
    prepare (expected t) t.plan.live.contains = true := by
  obtain ⟨_,size,replay⟩ := Mandatory.launch_iff.mp t.cert.property
  obtain ⟨image,entry,desc,_,start,_⟩ := Gate.replay_safe replay (⟨fun _ => False,by simp⟩)
  have rows := (execution_admitted start).2.2
  simp only [Gate.replay,certified,Hosted.Link.admit,Bool.and_eq_true] at replay
  have e := (Bool.and_eq_true _ _ |>.mp t.checked).2
  have exits : ExitLinks.check t.program.code t.plan.table t.links t.links = true := by
    unfold CliDispatch.checkExit at e
    split at e
    · contradiction
    · have ok := (Bool.and_eq_true _ _ |>.mp e).1
      rw [(ExitLinks.exact_links ok).1] at ok
      exact ok
  change pub = t.cert.val.bytes at image
  rw [image] at size
  simp only [prepare,expected,Bool.and_eq_true]
  exact ⟨⟨⟨⟨decide_eq_true ⟨size,entry.symm,desc.symm⟩,rows⟩,replay.2.1⟩,replay.2.2.1⟩,exits⟩

theorem equivalent (t : Ticket src pub lock pin) (sel : RustCursor.check selector = true) :
    Run selector (some (expected t)) t.plan.live.contains env s ↔
      Cursor.Reach t.cert env t.code s := by
  refine ⟨fun path => Vm.run_iff.mp ((RustCursor.reach_iff sel).mp (refines path)),?_⟩
  intro path
  have rust := (RustCursor.reach_iff sel).mpr (Vm.run_iff.mpr path)
  clear path
  induction rust with
  | start => exact .start rfl (enabled t)
  | next _ allowed advanced ih => exact .next ih rfl allowed advanced

theorem deadlock_free (sources : CliInputs.check inputs = true) (matchesHost : Realizes t v)
    (run : Run inputs.selector (some v) live env s) :
    CliRust.admit t inputs (some v) = true ∧ s.stop ≠ some .badCode ∧
    s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  have ok := admission sources matchesHost run
  obtain ⟨_,cursor,same,_⟩ := required ok
  cases Option.some.inj same
  have path := (RustCursor.reach_iff cursor).mp (refines run)
  exact ⟨ok,(Vm.run_safe path).2.2.2.2⟩

theorem received (sources : CliInputs.check inputs = true) (checked : receiver t v = true)
    (run : Run inputs.selector (some v) live env s) :
    CliRust.admit t inputs (some v) = true ∧ s.stop ≠ some .badCode ∧
    s.mode ≠ .internal ∧ s.mode ≠ .reentered :=
  deadlock_free sources (realizes_iff.mp checked) run

#print axioms realizes_iff
#print axioms received
#print axioms forced
#print axioms admission
#print axioms refines
#print axioms enabled
#print axioms equivalent
#print axioms deadlock_free
end Omega.Synchronization.Compiler.CliInvocation
