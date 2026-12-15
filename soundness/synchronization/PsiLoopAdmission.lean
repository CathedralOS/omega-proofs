import PsiCallPackage
import PsiEntryNames
import PsiExitOrigin
import PsiLoopControl
import PsiNeutralExecution

namespace Omega.Synchronization.Compiler.LoopAdmission
open Hosted Hosted.Link Serial Cursor LoopControl

-- A package is closed only when this is its sole product file. The
-- reviewed numeric policy is the only permitted library import.
def extract (src : CallPackage.Bundle) : Option (List LoopSource.State) := do
  guard (CallPackage.checkBuild src.build)
  let [("main.omg",root)] := src.files | none
  LoopSource.parse root

def Source (src : CallPackage.Bundle) (states : List LoopSource.State) : Prop :=
  (∃ product targets, "linux_x86_64" ∈ targets ∧ targets.Nodup ∧
    CallSource.tokens src.build = some (CallPackage.buildTokens product targets)) ∧
  ∃ root program, src.files = [("main.omg",root)] ∧
    LoopSource.tokens root = some (LoopSource.render program) ∧
    LoopSource.WellFormed program ∧ states = LoopSource.project program

variable {src : CallPackage.Bundle} {states : List LoopSource.State}

theorem source (ok : extract src = some states) : Source src states := by
  obtain ⟨_, build, rest⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨CallPackage.build_exact (by simpa [guard, failure] using build), ?_⟩
  split at rest
  next root same =>
    obtain ⟨program,tokens,wf,eq⟩ := LoopSource.exact rest
    exact ⟨root,program,same,tokens,wf,eq⟩
  · contradiction

structure Evidence where
  states : List LoopSource.State
  directory : EntryNames.Names
  position : Nat
  relation : List Point

def Evidence.program (e : Evidence) (ms : List Control.Description) : Program :=
  ⟨e.states,e.directory.names,Control.link [] ms⟩

def Agrees (q : Request) (ms : List Control.Description) (e : Evidence) : Prop :=
  q.entry = 1 ∧ e.directory.entry = q.entry ∧
    e.directory.names.map Prod.fst = ms.map Control.Description.id ∧
    e.directory.names.take e.states.length = (e.states.zipIdx 1).map (fun (s,i) => (i,s.name)) ∧
    (e.states.map LoopSource.State.name).Nodup ∧
    NeutralExecution.check ms = true ∧
    verify (e.program ms) e.relation = true

instance (q ms e) : Decidable (Agrees q ms e) := by unfold Agrees; infer_instance

-- Independent publication must pass before probing either installation.
def translation (src : CallPackage.Bundle) (q : Request) (ms : List Control.Description) :
    Option Evidence := do
  let states ← extract src
  let names ← EntryNames.decode? q.bytes
  let (entry,position,n) ← ExitWire.wrappingCatalog? q.bytes
  let rel := propose ⟨states,names.names,Control.link [] ms⟩
  let e : Evidence := ⟨states,names,position,rel⟩
  if entry = q.entry ∧ n = ms.length ∧ Agrees q ms e then some e else none

def Published (src : CallPackage.Bundle) (q : Request) (ms : List Control.Description)
    (e : Evidence) : Prop :=
  Source src e.states ∧ EntryNames.decode? q.bytes = some e.directory ∧
    ExitWire.wrappingCatalog? q.bytes = some (q.entry,e.position,ms.length) ∧
    ExitWire.catalog? q.bytes = some (.empty q.entry e.position) ∧
    Agrees q ms e ∧ Closed (e.program ms) e.relation

variable {q : Request} {ms : List Control.Description} {e : Evidence}
  {offers : Offers} {table : Bindings} {published installed : ExitLinks.Links}

theorem publishes (ok : translation src q ms = some e) : Published src q ms e := by
  obtain ⟨ss,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,names,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨id,pos,n⟩,bytes,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  next h =>
    cases rest
    obtain ⟨rfl,rfl,agree⟩ := h
    exact ⟨source read,names,bytes,ExitWire.wrapping_sound bytes,agree,
      verified agree.2.2.2.2.2.2⟩
  · contradiction

def check (src : CallPackage.Bundle) (q : Request) (offers : Offers) (table : Bindings)
    (ms : List Control.Description) (published installed : ExitLinks.Links) : Bool :=
  match translation src q ms with
  | none => false
  | some e => decide (ExitOrigin.EmptyTable q offers table ms published installed e.position)

theorem coverage (ok : check src q offers table ms published installed = true) :
    ExitOrigin.covers q offers table ms published installed = true ∧
    ∃ e, Published src q ms e ∧ ExitOrigin.EmptyTable q offers table ms published installed e.position := by
  unfold check at ok
  split at ok
  · contradiction
  next issued =>
    have facts := publishes issued
    have empty := of_decide_eq_true ok
    exact ⟨by simp [ExitOrigin.covers, facts.2.2.2.1, empty], _, facts, empty⟩

theorem unsupported (outside : ∀ ss, ¬ Source src ss) :
    check src q offers table ms published installed = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,e,facts,_⟩ := coverage ok
  exact outside _ facts.1

variable {bs : List Body} {catalog : List Nat} {capture : Option Installation}
  {live : Nat → Bool} {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {vm : List Vm.Lowered}

-- No trace or loop bound. Every active or saved instruction has both
-- a correspondence with the source control and the exact VM fetch.
def Explained (p : Program) (relation : List Point) (vm : List Vm.Lowered) (pc : PC) : Prop :=
  Exposes p.code pc ∧
    ∃ g a next site, Point.mk pc g ∈ relation ∧ fetch p.code pc = some a ∧
      Matches p pc g a next ∧ (∀ v ∈ next, v ∈ relation) ∧
      NeutralExecution.allowed a = true ∧ Vm.selectSite p.code vm pc = some site ∧
      Vm.accepted p.code pc site = true ∧ Vm.fetch p.code pc site = some a

theorem all_runs (env : Environment) (control : Control.check c ms vm = true)
    (ok : check src q offers table ms published installed = true) :
    let code := Control.link table ms
    Mandatory.launch q bs offers catalog table capture live = some c.val ∧
    capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
    Vm.ManifestReach c env code vm (initial code c.val.entry) ∧
    (∀ s, Vm.ManifestReach c env code vm s ↔ Cursor.Reach c env code s) ∧
    ∃ e, Published src q ms e ∧ ExitOrigin.EmptyTable q offers table ms published installed e.position ∧
      ∀ s, Vm.ManifestReach c env code vm s →
        s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered ∧
        (s.mode = .running ∨ s.mode = .paused) ∧
        ∀ pc ∈ s.pc :: s.saved, Explained (e.program ms) e.relation vm pc := by
  obtain ⟨bound,e,facts,empty⟩ := coverage ok
  have noBindings := empty.2.2.2.2.1
  subst table
  obtain ⟨launch,start,equiv,safe⟩ := ExitOrigin.covered_runs env control bound
  obtain ⟨cap,bytes,entry,_⟩ := safe _ start
  refine ⟨launch,cap,bytes,entry,start,equiv,e,facts,empty,?_⟩
  have ⟨_,_,_,_,agree,closed⟩ := facts
  have root : Inside e.relation (enter (e.program ms).code c.val.entry) := by
    obtain ⟨_,program,_,_,_,shape⟩ := facts.1.2
    rw [← entry, agree.1]
    refine ⟨.body program.start.flow, closed.1 _ ?_⟩
    simp [starts, definitions, Evidence.program, shape, LoopSource.project]
  intro s path
  obtain ⟨_,_,_,_,stop,internal,reentered⟩ := safe s path
  obtain ⟨modes,_,frames⟩ := NeutralExecution.invariant control agree.2.2.2.2.2.1 path
  refine ⟨stop,internal,reentered,modes,?_⟩
  intro pc frame
  obtain ⟨finite,g,a,next,member,read,matched,destinations⟩ :=
    LoopControl.invariant closed root ((equiv _).mp path) pc frame
  obtain ⟨b,site,allowed,canonical,selected,accepted,lowered⟩ := frames pc frame
  cases Option.some.inj (canonical.symm.trans read)
  exact ⟨finite,g,_,next,site,member,read,matched,destinations,allowed,selected,accepted,lowered⟩

-- Both installed images must pass their own checks. Their live sets
-- need not be syntactically identical. A single source relation suffices
-- for the active and suspended frames of either execution.
theorem paired {other : Bindings} {second : Option Installation} {active : Nat → Bool}
    {saved : Mandatory.CertifiedPsi q bs offers catalog other second active}
    {links : ExitLinks.Links} (env : Environment)
    (control : Control.check c ms vm = true)
    (firstCheck : check src q offers table ms published installed = true)
    (secondCheck : check src q offers other ms published links = true)
    (same : matchesInstallation c.val saved.val = true) :
    let directRun := Vm.ManifestReach c env (Control.link table ms) vm
    let savedRun := Vm.ManifestReach saved env (Control.link other ms) vm
    ∃ e, Published src q ms e ∧
      capture = some c.val ∧ second = some saved.val ∧
      c.val.bytes = q.bytes ∧ saved.val.bytes = q.bytes ∧
      table = [] ∧ other = [] ∧ directRun (initial (Control.link table ms) c.val.entry) ∧
      savedRun (initial (Control.link other ms) saved.val.entry) ∧
      (∀ s, directRun s ↔ savedRun s) ∧
      ∀ s, directRun s ∨ savedRun s →
        s.mode ≠ .internal ∧ s.mode ≠ .reentered ∧
        ∀ pc ∈ s.pc :: s.saved, Explained (e.program ms) e.relation vm pc := by
  obtain ⟨control',_,_,start',equiv,_⟩ := Control.paired_runs env control same
  obtain ⟨_,hold,bytes,_,start,_,e,pub,empty,safe⟩ := all_runs env control firstCheck
  obtain ⟨_,hold',bytes',_,_,_,_,_,empty',_⟩ := all_runs env control' secondCheck
  refine ⟨e,pub,hold,hold',bytes.symm,bytes'.symm,empty.2.2.2.2.1,
    empty'.2.2.2.2.1,start,start',equiv,?_⟩
  intro s path
  obtain ⟨_,internal,reentry,_,frames⟩ := safe s (path.elim id (equiv s).mpr)
  exact ⟨internal,reentry,frames⟩

#print axioms paired
#print axioms source
#print axioms publishes
#print axioms coverage
#print axioms unsupported
#print axioms all_runs

end Omega.Synchronization.Compiler.LoopAdmission
