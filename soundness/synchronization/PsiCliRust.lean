import PsiCliPreflight
import PsiRustDispatch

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
  decide (v.code = program.code ∧ v.offers = program.offers ∧ v.bindings = plan.table ∧
    v.requirements = links ∧ v.exits = links ∧ v.installation.entry = 1 ∧
    v.installation.descriptors = [] ∧ v.installation.bytes = pub ∧
    v.installation.bodies = (source program).map (bind plan.table))

def check (t : Ticket src pub lock pin) (selector : ByteArray) (v : View) : Bool :=
  RustCursor.check selector && matchesPlan t.program t.plan t.links pub v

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
    | some plan => matchesPlan program plan (ExitOrigin.expected program.code d) pub v
  | _,_ => false

theorem replay_exact (ticket : Ticket src pub lock pin) (ok : replay pub v = true)
    (cursor : RustCursor.check selector = true) : check ticket selector v = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,d,exits,links,_⟩ := bound ticket
  simp only [replay,ticket.decoded,exits,ticket.derived] at ok
  simp only [check,cursor,links,ok,Bool.and_self]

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

#print axioms exact
#print axioms replay_exact
#print axioms paired
#print axioms all_runs
end Omega.Synchronization.Compiler.CliRust
