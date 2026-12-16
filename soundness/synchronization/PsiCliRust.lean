import PsiCliPreflight
import PsiRustDispatch
import PsiCliInputs

namespace Omega.Synchronization.Compiler.CliRust
open Hosted Hosted.Link Serial CliPreflight

-- All the live inputs to the model, without a VM manifest. Installation
-- includes bytes, selected entry, body IDs, edges, rows and descriptor IDs.
structure View where
  installation : Installation
  code : List Control.Description
  offers : Offers
  bindings : Bindings
  requirements : ExitLinks.Links
  exits : ExitLinks.Links

variable {src : CliBuild.Inputs} {pub lock pin selector : ByteArray}
  {t : Ticket src pub lock pin} {v : View}

def expected (t : Ticket src pub lock pin) : View :=
  ⟨t.cert.val,t.program.code,t.program.offers,t.plan.table,t.links,t.links⟩

def matchesPlan (program : CliCode.Program) (plan : CliDispatch.Plan)
    (links : ExitLinks.Links) (pub : ByteArray) (v : View) : Bool :=
  decide (v.bindings = plan.table ∧ v.offers = program.offers ∧ v.requirements = links ∧
    v.exits = links ∧ v.installation.entry = 1 ∧ v.installation.descriptors = [] ∧
    v.installation.bytes = pub ∧ v.code = program.code ∧
    v.installation.bodies = (source program).map (bind plan.table))

def check (t : Ticket src pub lock pin) (selector : ByteArray) (v : View) : Bool :=
  RustCursor.check selector && matchesPlan t.program t.plan t.links pub v

-- A missing actual installation cannot be substituted by the proposal.
def admit (t : Ticket src pub lock pin) (inputs : CliInputs.Sources) (actual : Option View) : Bool :=
  CliInputs.check inputs && actual.any (check t inputs.selector)

theorem exact (ok : check t selector v = true) :
    RustCursor.check selector = true ∧ v = expected t := by
  obtain ⟨cursor,h⟩ := Bool.and_eq_true _ _ |>.mp ok
  have inst := (bound t).2.2.1
  rcases v with ⟨⟨image,entry,bodies,catalog⟩,code,offers,table,publicLinks,exits⟩
  simp only [matchesPlan,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨cursor,by rw [expected,inst]; rfl⟩

-- Check old publication/dispatch reports in both directions against the
-- independently derived plan. The separate product check authenticates
-- the cuts. This comparison alone never constructs a ticket.
def replay (pub : ByteArray) (v : View) : Bool :=
  match CliCode.decode pub, CliDispatch.exits pub with
  | .ok program, some d =>
    match CliDispatch.propose program with
    | none => false
    | some plan => CliSelection.check pub program.candidates v.bindings &&
        matchesPlan program plan (ExitOrigin.expected program.code d) pub v
  | _,_ => false

theorem replay_exact (ticket : Ticket src pub lock pin) (ok : replay pub v = true)
    (cursor : RustCursor.check selector = true) : check ticket selector v = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,d,exits,links,_⟩ := bound ticket
  simp only [replay,ticket.decoded,exits,ticket.derived,Bool.and_eq_true] at ok
  simp only [check,cursor,links,ok.2,Bool.and_self]

theorem required {inputs actual} (ok : admit t inputs actual = true) :
    inputs.files.map ArgumentInstallation.stamp = CliInputs.expected ∧
    RustCursor.check inputs.selector = true ∧ actual = some (expected t) ∧
    check t inputs.selector (expected t) = true := by
  obtain ⟨sources,installed⟩ := Bool.and_eq_true _ _ |>.mp ok
  cases actual with
  | none => contradiction
  | some view =>
    have accepted : check t inputs.selector view = true := installed
    obtain ⟨cursor,rfl⟩ := exact accepted
    exact ⟨(CliInputs.exact sources).2.2.2.2.2.2,cursor,rfl,accepted⟩

theorem paired {a b : View} {selector'} (x : check t selector a = true)
    (y : check t selector' b = true) : a = b :=
  (exact x).2.trans (exact y).2.symm

-- Quantify over all lazy, validated lowerings and scheduler choices.
-- The bytes of the selector, not a sample trace, determine the Rust
-- operation / terminator / rejection split.
theorem all_runs (ok : check t selector v = true) (env : Environment) :
    let code := Control.link v.bindings v.code
    Mandatory.launch ⟨pub,1⟩ (source t.program) v.offers [] v.bindings
      (some v.installation) t.plan.live.contains = some v.installation ∧
    RustCursor.Reach selector t.cert env code (Cursor.initial code 1) ∧
    (∀ s, RustCursor.Reach selector t.cert env code s ↔ Cursor.Reach t.cert env code s) ∧
    ∀ s, RustCursor.Reach selector t.cert env code s →
      (∀ pc ∈ s.pc :: s.saved, ∃ op,
        instruction v.installation.bytes pc = some op ∧
        (∃ site, Vm.accepted code pc site = true) ∧
        (∀ site, Vm.accepted code pc site = true →
          RustCursor.fetch selector code pc site = some (Control.action v.bindings op)) ∧
        (∀ id, Control.action v.bindings op ≠ .unbound id)) ∧
      (∀ site u next, RustCursor.step selector code site u s = some next ↔
        Vm.accepted code s.pc site = true ∧ Cursor.step code u s = next) ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨cursor,rfl⟩ := exact ok
  dsimp only [expected]
  obtain ⟨start,equiv,runs⟩ := CliPreflight.all_runs t env
  refine ⟨?_,(RustCursor.reach_iff cursor).mpr start,
    fun s => (RustCursor.reach_iff cursor).trans (equiv s),?_⟩
  · conv => lhs; rw [(bound t).2.2.1]
    exact t.cert.property
  intro s path
  have run := (RustCursor.reach_iff cursor).mp path
  obtain ⟨frames,steps,safe⟩ := runs s run
  refine ⟨?_,fun site u next => ?_,safe⟩
  · intro pc mem
    obtain ⟨op,read,available,issued,active⟩ := frames pc mem
    rw [(bound t).2.2.2.1]
    exact ⟨op,read,available,fun site h =>
      (RustCursor.fetch_exact cursor h).trans (issued site h),active⟩
  · rw [RustCursor.step_exact cursor run]
    exact steps site u next

-- A slot in any live frame (also a suspended caller) has an independently
-- licensed resolution. Fact 253 is allowed in the publication only. The
-- machine ID, block ID and position all come from the image lookup.
theorem provider_at (ok : check t selector v = true) {env : Environment} {s pc id exit}
    (path : RustCursor.Reach selector t.cert env (Control.link v.bindings v.code) s)
    (frame : pc ∈ s.pc :: s.saved)
    (read : instruction pub pc = some (.slot id exit)) :
    let key := Control.slotKey id exit
    ∃ fact target, v.bindings.lookup key = some (fact,target) ∧ fact ≠ 253 ∧
      CliDispatch.Licensed t.program key fact target ∧
      ∀ site, Vm.accepted (Control.link v.bindings v.code) pc site = true →
        RustCursor.fetch selector (Control.link v.bindings v.code) pc site =
          some (Control.action v.bindings (.slot id exit)) := by
  obtain ⟨_,_,_,runs⟩ := all_runs ok env
  obtain ⟨op,seen,_,dispatch,active⟩ := (runs s path).1 pc frame
  obtain ⟨_,same⟩ := exact ok
  subst v
  dsimp only [expected] at seen dispatch active ⊢
  rw [(bound t).2.2.2.1,read] at seen
  cases Option.some.inj seen
  simp only [instruction,t.decoded,Except.toOption,Option.bind_some,SiteWire.lookup] at read
  obtain ⟨m,hm,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b,hb,hs⟩ := Option.bind_eq_some_iff.mp rest
  have machine : Control.inventory m ∈ source t.program :=
    List.mem_map_of_mem (List.mem_of_find?_eq_some hm)
  have row : (38,Control.slotKey id exit) ∈ (Control.inventory m).rows := by
    exact List.mem_append_left _ (List.mem_map.mpr ⟨.slot id exit,
      List.mem_flatMap.mpr ⟨b,List.mem_of_find?_eq_some hb,List.mem_of_getElem? hs⟩,rfl⟩)
  have replay := (Mandatory.launch_iff.mp t.cert.property).2.2
  have linked := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp replay).2).2
  obtain ⟨fact,target,hit,valid,_,_⟩ := Hosted.Link.site linked machine row
  have present : (Control.slotKey id exit,fact,target) ∈ t.plan.table := by
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    rw [eq]; simp
  have allowed := List.all_eq_true.mp (streams t).2.2 _ present
  have nonempty : fact ≠ 253 := by
    intro absent
    subst fact
    have zero : target = 0 := by
      unfold Hosted.Link.valid at valid
      split at valid <;> simp at valid
      exact valid.2
    subst target
    exact active id (Control.unbound_iff.mpr ⟨hit,valid⟩)
  exact ⟨fact,target,hit,nonempty,(of_decide_eq_true allowed).resolve_left nonempty,dispatch⟩

#print axioms provider_at
#print axioms exact
#print axioms replay_exact
#print axioms required
#print axioms paired
#print axioms all_runs
end Omega.Synchronization.Compiler.CliRust
