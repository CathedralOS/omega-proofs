import PsiCliMir

namespace Omega.Synchronization.Compiler.CliProduction
open Hosted Hosted.Link Serial CliRust CliPreflight CliOrdinary CliFlow

-- Values at different program points may differ. In particular the
-- product, the installation read back from it and the actual supplies
-- compared at the call site are not identified by this type.
structure Registers where
  program : CliCode.Program
  groups : CliClosure.Groups
  current : CliClosure.Roster
  selected : CliClosure.Roster
  retained : CliClosure.Roster
  readBack : CliClosure.Roster
  supplied : Frame
  view : View

-- Any finite prefix of the iteration. Even redundant iterations are
-- allowed. Returning a result requires the separate equality branch.
inductive Iterate (step : CliClosure.Roster → CliClosure.Roster) :
    CliClosure.Roster → CliClosure.Roster → Prop where
  | empty {x} : Iterate step x x
  | more {x y} : Iterate step (step x) y → Iterate step x y

theorem fixed {step x y} (iterations : Iterate step x y) (last : step y = y) :
    CliClosure.Settles step x y := by
  induction iterations with
  | empty => exact .done last
  | @more x y _ ih =>
    by_cases h : step x = x
    · rw [h] at ih
      exact ih last
    · exact .next h (ih last)

-- Observable results of individual Rust operations. These are the
-- primitive contracts of the projection. There is no Ticket, receiver
-- comparison, liveness oracle or bounded search in this semantics.
def closing (pub : ByteArray) (a : Registers) (e : Edge) : Prop :=
  (e = (22102,22103) →
    CliCode.decode pub = .ok a.program ∧ CliClosure.groups pub a.program = some a.groups ∧
    Iterate (CliClosure.advance a.program a.groups) [] a.current) ∧
  (e = (22185,22186) → CliClosure.advance a.program a.groups a.current = a.current)

def planning (a : Registers) (e : Edge) : Prop :=
  (e = (21026,21033) → a.selected = a.current) ∧
  (e = (21041,21042) → a.retained = a.selected)

def reading (a : Registers) (e : Edge) : Prop :=
  e = (23004,23006) → a.readBack = a.retained

-- Projection::capture obtains the bindings from the actual provider
-- positions. The identity is the immutable product that owns the image.
-- The byte comparison in Rust concerns its semantic section. It does
-- not authenticate the outer envelope or supply a new publication.
def building (pub : ByteArray) (a : Registers) (live : Nat → Bool) (e : Edge) : Prop :=
  let v := a.view
  let i := v.installation
  (e = (16022,16023) → captured pub a.supplied = some v) ∧
  (e = (16027,16028) → (i.bytes.size ≠ 0 ∧ i.entry = 1 ∧ i.descriptors = []) ∧
    Hosted.check reviewed i live = true) ∧
  (e = (16033,16034) → supported v.offers v.bindings = true ∧
    linked (v.code.map Control.inventory) v.bindings i = true ∧
    ExitLinks.check v.code v.bindings v.requirements v.exits = true)

def returned (g : Graph) (entry result : Nat) (branch : Edge → Prop) :=
  Path {g with entry, effects := [result]} branch result

-- Call/return summaries for the retained Runtime product of the two
-- ordinary producers, with no proposal override. Each successful call
-- must have a returning path in the appropriate body.
def issued (g : Graph) (pub : ByteArray) (a : Registers) : Prop :=
  returned g 22000 22189 (closing pub a) ∧
  returned g 21000 21045 (planning a) ∧
  returned g 23000 23006 (reading a)

def branch (g : Graph) (pub : ByteArray) (a : Registers) (live : Nat → Bool) (e : Edge) : Prop :=
  (e = CliMir.supply → issued g pub a ∧ a.supplied.supplied.checked = a.readBack) ∧
  (e = CliMir.binding →
    CliSupplies.assemble pub a.program a.supplied.supplied.checked = some a.supplied.supplied) ∧
  (e = CliMir.serial → returned g 16000 16036 (building pub a live))

def Arrived (b : CliMir.Blocks) (pc : Nat) (pub : ByteArray)
    (a : Registers) (live : Nat → Bool) : Prop :=
  Path {b.graph with entry := pc} (branch b.graph pub a live) 17000

variable {raw pub : ByteArray} {files : ArgumentInstallation.Inputs}
    {b : CliMir.Blocks} {a : Registers} {live : Nat → Bool} {pc : Nat}

theorem selection (ok : CliMir.review raw files = some b) (done : issued b.graph pub a) :
    CliCode.decode pub = .ok a.program ∧
    ∃ gs, CliClosure.groups pub a.program = some gs ∧
      CliClosure.Settles (CliClosure.advance a.program gs) [] a.readBack := by
  obtain ⟨closed,planned,loaded⟩ := done
  obtain ⟨decoded,groups,it⟩ := (CliMir.producer_guard ok
    (a := ⟨22000,22189,(22102,22103)⟩) (by decide) closed).1 rfl
  have last := (CliMir.producer_guard ok
    (a := ⟨22000,22189,(22185,22186)⟩) (by decide) closed).2 rfl
  have same := (CliMir.producer_guard ok
    (a := ⟨21000,21045,(21026,21033)⟩) (by decide) planned).1 rfl
  have retained := (CliMir.producer_guard ok
    (a := ⟨21000,21045,(21041,21042)⟩) (by decide) planned).2 rfl
  have readBack := CliMir.producer_guard ok
    (a := ⟨23000,23006,(23004,23006)⟩) (by decide) loaded rfl
  exact ⟨decoded,_,groups,by rw [readBack,retained,same]; exact fixed it last⟩

theorem constructed (ok : CliMir.review raw files = some b)
    (done : returned b.graph 16000 16036 (building pub a live)) :
    captured pub a.supplied = some a.view ∧ CliInvocation.prepare a.view live = true := by
  have view := (CliMir.constructor ok done (e := (16022,16023)) (by decide)).1 rfl
  obtain ⟨shape,rows⟩ := (CliMir.constructor ok done (e := (16027,16028)) (by decide)).2.1 rfl
  obtain ⟨offers,edges,links⟩ :=
    (CliMir.constructor ok done (e := (16033,16034)) (by decide)).2.2 rfl
  exact ⟨view,by simp only [CliInvocation.prepare,Bool.and_eq_true,decide_eq_true_eq]
                 exact ⟨⟨⟨⟨shape,rows⟩,offers⟩,edges⟩,links⟩⟩

variable {src lock pin} {t : Ticket src pub lock pin} {inputs : CliInputs.Sources}
    {env : Environment} {s : Cursor.Config}

-- Start at the MIR guest call, with unconstrained actual registers.
-- Recover the *same* frame from the producer, comparison, adapter and
-- serial guard cuts, before reducing even one guest instruction.
theorem before (ok : CliMir.review raw files = some b) (entry : pc ∈ CliMir.entries)
    (proof : CliSupplies.Checked t) (path : Arrived b pc pub a live) :
    receive pub a.supplied = some a.view ∧ CliInvocation.receiver t a.view = true ∧
      CliInvocation.prepare a.view live = true := by
  obtain ⟨r,route,checked⟩ := CliMir.checked ok entry
  unfold CliMir.route at route
  cases w : CliMir.witness {b.graph with entry := pc} 17000 with
  | none => simp [w] at route
  | some chain =>
    simp [w] at route
    subst r
    simp only [CliFlow.check,Bool.and_eq_true,List.contains_iff_mem] at checked
    obtain ⟨e,mem,success⟩ := dominates checked.1.1.1.1 path checked.1.2
    obtain ⟨prod,equality⟩ := success.1 (List.mem_singleton.mp mem)
    obtain ⟨decoded,gs,groups,settled⟩ := selection ok prod
    have selected : Selected pub a.supplied :=
      ⟨_,_,decoded,groups,by rw [equality]; exact settled⟩
    obtain ⟨_,install,adapters⟩ := dominates checked.1.1.1.2 path checked.1.2
    have bound : Bound pub a.supplied := ⟨_,decoded,adapters.2.1 (List.mem_singleton.mp install)⟩
    obtain ⟨_,finish,result⟩ := dominates checked.1.1.2 path checked.1.2
    obtain ⟨view,ready⟩ := constructed ok (result.2.2 (List.mem_singleton.mp finish))
    have same : receive pub a.supplied = some a.view := by
      have calculated := combine proof selected bound
      simp [fresh,decoded,Except.toOption] at calculated
      simp [captured,decoded,Except.toOption] at view
      simp [receive,decoded,Except.toOption,calculated,view,guard]
    exact ⟨same,(CliOrdinary.before proof same).2,ready⟩

-- Neither the receiver nor admission is a premise of the first step.
-- Resumption uses the same owner and the same view for every fetch.
inductive Run (b : CliMir.Blocks) (pc : Nat) (selector pub : ByteArray) (a : Registers)
    (live : Nat → Bool) (env : Environment) : Cursor.Config → Prop where
  | enter : Arrived b pc pub a live → Run b pc selector pub a live env
      (Cursor.initial (CliInvocation.code a.view) a.view.installation.entry)
  | resume {s u site next} : Run b pc selector pub a live env s →
      Cursor.Permitted env a.view.installation.bodies s u →
      RustCursor.step selector (CliInvocation.code a.view) site u s = some next →
      Run b pc selector pub a live env next

theorem refines (ok : CliMir.review raw files = some b) (entry : pc ∈ CliMir.entries)
    (proof : CliSupplies.Checked t) {selector}
    (path : Run b pc selector pub a live env s) :
    CliInvocation.receiver t a.view = true ∧ CliInvocation.Run selector (some a.view) live env s := by
  induction path with
  | enter arrives =>
    obtain ⟨_,received,prepared⟩ := before ok entry proof arrives
    exact ⟨received,.start rfl prepared⟩
  | resume _ allowed advanced ih => exact ⟨ih.1,.next ih.2 rfl allowed advanced⟩

theorem deadlock_free (ok : CliMir.review raw files = some b) (entry : pc ∈ CliMir.entries)
    (proof : CliSupplies.Checked t) (sources : CliInputs.check inputs = true)
    (path : Run b pc inputs.selector pub a live env s) :
    CliInvocation.receiver t a.view = true ∧ a.view = expected t ∧
    CliRust.admit t inputs (some a.view) = true ∧
    s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨received,execution⟩ := refines ok entry proof path
  obtain ⟨admitted,safe⟩ := CliInvocation.received sources received execution
  exact ⟨received,Option.some.inj (CliRust.required admitted).2.2.1,admitted,safe⟩

-- Rule out an empty launch relation. The search witnesses supply paths
-- only. Each contract below is discharged separately for the computed
-- installation, including those of the producer and constructor.
private theorem each {g : Graph} {i : Nat} {allow : Edge → Prop}
    (path : Path g (fun _ => True) i) (all : ∀ e, allow e) : Path g allow i := by
  induction path with
  | start => exact .start
  | move _ edge _ ih => exact .move ih edge (all _)

private theorem possible (ok : CliMir.review raw files = some b)
    {gate : CliMir.Gate} (member : gate ∈ CliMir.production) {allow : Edge → Prop}
    (all : ∀ e, allow e) : Path (gate.scope b.graph) allow gate.result := by
  have good := (CliMir.verified ok).2.2
  simp only [CliMir.verify,CliMir.Gate.valid,Bool.and_eq_true,List.all_eq_true] at good
  have reach := (good.1.1.1.1.2 gate member).2
  cases w : CliMir.witness (gate.scope b.graph) gate.result with
  | none => rw [w] at reach; contradiction
  | some chain =>
    rw [w] at reach
    exact each (reaches (chain := chain) reach) all

private theorem stages {step x y} (done : CliClosure.Settles step x y) :
    Iterate step x y ∧ step y = y := by
  induction done with
  | done fixed => exact ⟨.empty,fixed⟩
  | next _ _ ih => exact ⟨.more ih.1,ih.2⟩

theorem enabled (ok : CliMir.review raw files = some b) (entry : pc ∈ CliMir.entries)
    (proof : CliSupplies.Checked t) (env : Environment) (selector : ByteArray) :
    ∃ a, Run b pc selector pub a t.plan.live.contains env
      (Cursor.initial (CliInvocation.code (expected t)) (expected t).installation.entry) := by
  have calculation := proof.found
  obtain ⟨xs,done,assembled⟩ := Option.bind_eq_some_iff.mp calculation
  obtain ⟨gs,groups,closed⟩ := Option.bind_eq_some_iff.mp done
  have same : proof.supplies.checked = xs := by
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp assembled
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
    exact (congrArg CliSupplies.Installation.checked (Option.some.inj last)).symm
  let a : Registers := ⟨t.program,gs,xs,xs,xs,xs,initial proof,expected t⟩
  have produced : issued b.graph pub a := by
    obtain ⟨it,stable⟩ := stages (CliClosure.settled closed)
    exact ⟨possible ok (gate := ⟨22000,22189,(22185,22186)⟩) (by decide)
             (allow := closing pub a) (fun _ => ⟨fun _ => ⟨t.decoded,groups,it⟩,fun _ => stable⟩),
           possible ok (gate := ⟨21000,21045,(21026,21033)⟩) (by decide)
             (allow := planning a) (fun _ => ⟨fun _ => rfl,fun _ => rfl⟩),
           possible ok (gate := ⟨23000,23006,(23004,23006)⟩) (by decide)
             (allow := reading a) (fun _ _ => rfl)⟩
  have view : captured pub (initial proof) = some (expected t) := by
    have inst := CliOrdinary.installed proof
    simpa [captured,receive,t.decoded,Except.toOption,initial,CliSupplies.readmit,
      CliSupplies.agrees,proof.found,guard] using inst
  have built : returned b.graph 16000 16036 (building pub a t.plan.live.contains) := by
    have good := (CliMir.verified ok).2.2
    simp only [CliMir.verify,Bool.and_eq_true] at good
    have reach := good.1.1.2
    cases w : CliMir.witness (CliMir.constructorGraph b.graph) 16036 with
    | none => rw [w] at reach; contradiction
    | some chain =>
      rw [w] at reach
      apply each (reaches (chain := chain) reach)
      have prep := CliInvocation.enabled t
      simp only [CliInvocation.prepare,Bool.and_eq_true,decide_eq_true_eq] at prep
      exact fun _ => ⟨fun _ => view,fun _ => prep.1.1.1,
        fun _ => ⟨prep.1.1.2,prep.1.2,prep.2⟩⟩
  refine ⟨a,Run.enter ?_⟩
  obtain ⟨r,route,checked⟩ := CliMir.checked ok entry
  unfold CliMir.route at route
  cases w : CliMir.witness {b.graph with entry := pc} 17000 with
  | none => simp [w] at route
  | some chain =>
    simp [w] at route
    subst r
    simp only [CliFlow.check,Bool.and_eq_true] at checked
    apply each (reaches checked.2)
    exact fun _ => ⟨fun _ => ⟨produced,same⟩,
      fun _ => by simpa only [a,initial,same] using assembled,fun _ => built⟩

#print axioms enabled
#print axioms fixed
#print axioms selection
#print axioms constructed
#print axioms before
#print axioms refines
#print axioms deadlock_free
end Omega.Synchronization.Compiler.CliProduction
