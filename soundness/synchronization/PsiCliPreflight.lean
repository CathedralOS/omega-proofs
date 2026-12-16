import PsiCliSelection
import PsiCliDispatch
import PsiCliStreams
import PsiSiteExecution

namespace Omega.Synchronization.Compiler.CliPreflight
open Hosted Hosted.Link Serial CliCode CliDispatch

def source (p : Program) := p.code.map Control.inventory
def installed (pub : ByteArray) (p : Program) (t : Bindings) : Installation :=
  ⟨pub,1,(source p).map (bind t),[]⟩

def directory (pub : ByteArray) (p : Program) : Bool :=
  match CliSnapshot.directory? .hosted pub with
  | none => false
  | some d => decide (d.names.map Prod.fst = p.code.map Control.Description.id)

def profile (pub : ByteArray) (p : Program) (plan : Plan) (links : ExitLinks.Links) : Bool :=
  let t := plan.table
  let live := plan.live.contains
  CliStreams.check pub p.code CliStreams.stdout t 1 &&
    CliStreams.check pub p.code CliStreams.stderr t 2 && licensed p t &&
    directory pub p && CliSnapshot.dispatch t && CliSnapshot.numeric .hosted pub t &&
    CliSnapshot.grants p.code live t && CliFlock.check .hosted pub p.code live t [] &&
    checkExit pub p.code t links

-- There is no trace, captured dispatch, inspector graph, pre-lowered VM
-- or path argument here. The approved pin must be supplied by the host.
structure Ticket (src : CliBuild.Inputs) (pub lock pin : ByteArray) where
  build : CliBuild.check src = true
  reviewed : CliProduct.review .hosted pub lock pin = true
  program : Program
  decoded : CliCode.decode pub = .ok program
  plan : Plan
  derived : propose program = some plan
  links : ExitLinks.Links
  supplied : CliSelection.check pub program.candidates plan.table = true
  checked : profile pub program plan links = true
  cert : Mandatory.CertifiedPsi ⟨pub,1⟩ (source program) program.offers [] plan.table
    (some (installed pub program plan.table)) plan.live.contains
  ready : Cursor.admit cert.val.bodies (Control.link plan.table program.code) = true

def issue (src : CliBuild.Inputs) (pub lock pin : ByteArray) :
    Except String (Ticket src pub lock pin) := do
  if h : CliBuild.check src then
    if r : CliProduct.review .hosted pub lock pin then
      match d : CliCode.decode pub with
      | .error e => throw e
      | .ok p =>
        let some exits := CliDispatch.exits pub | throw "missing CLI completion requirement"
        let links := ExitOrigin.expected p.code exits
        match a : propose p with
        | none => throw "ambiguous CLI dispatch"
        | some plan =>
          if s : CliSelection.check pub p.candidates plan.table then
            if k : profile pub p plan links then
              let some cert := Mandatory.certify ⟨pub,1⟩ (source p) p.offers [] plan.table
                (some (installed pub p plan.table)) plan.live.contains | throw "CLI graph refused"
              if v : Cursor.admit cert.val.bodies (Control.link plan.table p.code) then
                return ⟨h,r,p,d,plan,a,links,s,k,cert,v⟩
              else throw "CLI execution cursor refused"
            else throw "CLI dispatch or directory differs"
          else throw "CLI guest bindings disagree with the executable's provider selections"
    else throw "CLI image or host contract differs"
  else throw "unreviewed CLI build"

variable {src : CliBuild.Inputs} {pub lock pin : ByteArray}

def Ticket.code (t : Ticket src pub lock pin) := Control.link t.plan.table t.program.code

def instruction (pub : ByteArray) (pc : Cursor.PC) : Option Control.Site :=
  (CliCode.decode pub).toOption.bind fun p => SiteWire.lookup p.code pc

theorem streams (t : Ticket src pub lock pin) :
    CliStreams.check pub t.program.code CliStreams.stdout t.plan.table 1 = true ∧
    CliStreams.check pub t.program.code CliStreams.stderr t.plan.table 2 = true ∧
    licensed t.program t.plan.table = true := by
  have ok := t.checked
  simp only [profile,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨out,err⟩,approved⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  exact ⟨out,err,approved⟩

theorem fetch (t : Ticket src pub lock pin) (pc : Cursor.PC) :
    Cursor.fetch t.code pc = (instruction pub pc).map (Control.action t.plan.table) := by
  simp [Ticket.code,Cursor.fetch,Control.link,instruction,t.decoded,Except.toOption,SiteWire.lookup,
    List.find?_map,Option.bind_map,Option.map_bind,Function.comp_def]

theorem bound (t : Ticket src pub lock pin) :
    src = CliBuild.expected ∧ pin = SourceDigest.digest lock ∧
    t.cert.val = installed pub t.program t.plan.table ∧
    t.cert.val.bytes = pub ∧ t.cert.val.entry = 1 ∧ t.cert.val.descriptors = [] ∧
    t.cert.val.bodies = (source t.program).map (bind t.plan.table) ∧
    CliSnapshot.grants t.program.code t.plan.live.contains t.plan.table = true ∧
    CliFlock.check .hosted pub t.program.code t.plan.live.contains t.plan.table [] = true ∧
    ∃ d, exits pub = some d ∧ t.links = ExitOrigin.expected t.program.code d ∧
      ExitOrigin.Matches ⟨pub,1⟩ t.plan.table t.program.code t.links d 185 := by
  have same := (Option.some.inj (Mandatory.launch_iff.mp t.cert.property).1).symm
  have ok := t.checked
  simp only [profile,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true t.build,(CliProduct.exact t.reviewed).1,same,?_,?_,?_,?_,
    ok.1.1.2,ok.1.2,completion ok.2⟩ <;> rw [same] <;> rfl

-- Every allowed lowering, including fresh choices on successive cache
-- misses, must fetch the action from the executable at the same position.
-- A valid lowering exists at every current and saved return address.
theorem all_runs (t : Ticket src pub lock pin) (env : Environment) :
    Vm.Reach t.cert env t.code (Cursor.initial t.code 1) ∧
    (∀ s, Vm.Reach t.cert env t.code s ↔ Cursor.Reach t.cert env t.code s) ∧
    ∀ s, Vm.Reach t.cert env t.code s →
      (∀ pc ∈ s.pc :: s.saved, ∃ op,
        instruction pub pc = some op ∧ (∃ site, Vm.accepted t.code pc site = true) ∧
        (∀ site, Vm.accepted t.code pc site = true →
          Vm.fetch t.code pc site = some (Control.action t.plan.table op)) ∧
        (∀ id, Control.action t.plan.table op ≠ .unbound id)) ∧
      (∀ site u next, Vm.step t.code site u s = some next ↔
        Vm.accepted t.code s.pc site = true ∧ Cursor.step t.code u s = next) ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  refine ⟨?_,fun _ => Vm.run_iff,?_⟩
  · have start : Vm.Reach t.cert env t.code (Cursor.initial t.code t.cert.val.entry) :=
      .start t.ready
    rw [(bound t).2.2.2.2.1] at start
    exact start
  intro s path
  have cursor := Vm.run_refines path
  obtain ⟨ok,valid,_⟩ := Cursor.run_refines cursor
  refine ⟨?_,fun _ _ _ => Vm.step_exact ok,(Vm.run_safe path).2.2.2.2⟩
  intro pc mem
  have ready : Cursor.ready t.code pc = true := by
    rcases List.mem_cons.mp mem with rfl | saved
    · exact valid.1
    · exact valid.2.1 _ saved
  obtain ⟨slot,checked⟩ := Vm.available ok ready
  obtain ⟨actual,found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨op,read,eq⟩ := Option.map_eq_some_iff.mp ((fetch t pc).symm.trans found)
  subst actual
  refine ⟨op,read,⟨slot,checked⟩,fun _ h => (Vm.fetch_exact ok h).trans found,?_⟩
  intro id bad
  exact Cursor.unbound_unreachable cursor mem id (found.trans (congrArg some bad))

#print axioms streams
#print axioms fetch
#print axioms bound
#print axioms all_runs
end Omega.Synchronization.Compiler.CliPreflight
