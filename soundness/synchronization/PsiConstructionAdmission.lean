import PsiConstructionGraph
import PsiConstructionRuntime

namespace Omega.Synchronization.Compiler.Construction
open Hosted Hosted.Link Serial Mandatory

variable {p : Project} {pub : ByteArray} {ms : List Control.Description}

-- The verified Build reader fixes the policy. No proof argument supplied
-- by the producer chooses the console profile or the entry point.
theorem console (ok : check p pub ms = true) :
    ∃ plan, ServiceBuild.extract p.build.source = some plan ∧
      plan.product = "omega_construction" ∧ plan.entry = "entry_start" ∧
      ServiceAdmission.profile plan = .console := by
  obtain ⟨_,_,_,_,_,src,_⟩ := graph_exact ok
  obtain ⟨plan,h,product,entry,perm⟩ := (reviewed src).1
  have n : plan.services.length = 3 := perm.length_eq
  have a : plan.services ≠ ["ProcessExit"] := by intro eq; simp [eq] at n
  have b : ¬plan.services.Perm ServiceBuild.output := by
    intro pair
    have two : plan.services.length = 2 := pair.length_eq
    omega
  exact ⟨plan,h,product,entry,by simp [ServiceAdmission.profile,a,b]⟩

-- All evidence below is for the same bytes, including on saved reload.
-- None of the files, machine names or graph edges are host premises.
def Accounted (p : Project) (pub : ByteArray) (ms : List Control.Description) : Prop :=
  p.stamps = inventory ∧
  (∃ f : NameFrame, f.ReadFrom pub ∧ slotOwners pub f ms = true) ∧
  ∃ ds ws app providers groups frame,
    reviewProject p = some ds ∧ NameFrame.ReadFrom frame pub ∧ CheckedNames pub frame ws ∧
    Paired (fun (d : WaitDecl) (r : Nat × List Control.Site) => appId ws d.path = some r.1 ∧
      Paired (fun name s => targetSite ws d.file name = some s) d.calls r.2) ds app ∧
    providerRows ws = some providers ∧ cycles ws = some groups ∧
    matchesGraph ds ws ms app providers groups = true

theorem accounted (ok : check p pub ms = true) : Accounted p pub ms := by
  obtain ⟨ds,ws,app,providers,groups,read,names,calls,external,cyclic,agree⟩ := graph_exact ok
  obtain ⟨frame,raw,checked⟩ := names_exact names
  exact ⟨(reviewed read).2.1,slots_exact ok,ds,ws,app,providers,groups,frame,read,raw,checked,
    all_calls calls,external,cyclic,agree⟩

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {source : ByteArray} {vm : List Vm.Lowered} {published installed : ExitLinks.Links}
    {env : Environment} {s : Cursor.Config}
    (src : RustCursor.check source = true)
    (control : Control.check c ms vm = true)
    (services : ServiceAdmission.check p.build q offers table ms published installed live = true)
    (profile : check p q.bytes ms = true)
    (bodies : SiteWire.check (some .console) q.bytes ms = true)

include src control services profile bodies

-- An accepted installation has a start state. All subsequent steps
-- agree with the selected VM and the checked control interpreter.
theorem starts (env : Environment) :
    let code := Control.link table ms
    Mandatory.launch q bs offers catalog table capture live = some c.val ∧
    Accounted p c.val.bytes ms ∧
    RustCursor.Reach source c env code (Cursor.initial code c.val.entry) ∧
    ∀ state, RustCursor.Reach source c env code state ↔ Cursor.Reach c env code state := by
  obtain ⟨launch,start,same,safe⟩ := ServiceAdmission.all_runs env control services
  obtain ⟨initial,agree,_⟩ := RustCursor.all_runs env src control bodies
  have bytes := (safe _ start).2.1
  exact ⟨launch,bytes ▸ accounted profile,initial,fun state => (agree state).trans (same state)⟩

-- Pauses are sponsor decisions. A machine waiting on a host response
-- must have just consumed one of the two concrete granted descriptors.
-- Running machines can take every permitted step on the installed code.
theorem deadlock_free
    (path : RustCursor.Reach source c env (Control.link table ms) s) :
    let code := Control.link table ms
    capture = some c.val ∧ q.bytes = c.val.bytes ∧
    Accounted p c.val.bytes ms ∧
    s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered ∧
    (s.mode = .outside →
      s.stop = none ∧ env.descriptor .outside ∧
      ∃ before id, RustCursor.Reach source c env code before ∧
        before.mode = .running ∧ before.stop = none ∧
        s = { before with pc := before.pc.next, mode := .outside } ∧
        (id = 10 ∨ id = 11) ∧
        RustCursor.DescriptorAt .console c.val.bytes table before.pc id ∧
        Endpoint c.val.bytes before.pc id) ∧
    (s.stop = none → s.mode = .running →
      ∃ site, Vm.accepted code s.pc site = true ∧
        ∀ u, Cursor.Permitted env c.val.bodies s u →
          Cursor.Valid code (Cursor.step code u s) ∧
          RustCursor.step source code site u s = some (Cursor.step code u s)) := by
  obtain ⟨_,account,_,same⟩ := starts src control services profile bodies env
  have run := (same _).mp path
  obtain ⟨cap,bytes,_,_,stop,internal,reentry⟩ := Cursor.run_safe run
  refine ⟨cap,bytes,account,stop,internal,reentry,?_,?_⟩
  · intro waiting
    obtain ⟨plan,found,_,_,kind⟩ := console profile
    have wire : SiteWire.check (some (ServiceAdmission.profile plan)) q.bytes ms = true := by
      rw [kind]; exact bodies
    obtain ⟨active,host,before,_,_,id,prior,running,mode,_,_,_,_,_,_,after,slot⟩ :=
      RustCursor.wait_origin src control services found wire path waiting
    rw [kind] at slot
    have role : id = 10 ∨ id = 11 := slot.1.imp And.right And.right
    obtain ⟨frame,read,owners⟩ := account.2.1
    rw [bytes] at bodies
    exact ⟨active,host,before,id,prior,mode,running,after,role,slot,
      endpoint read owners bodies role slot.2.1⟩
  · intro active running
    obtain ⟨frames,step,_⟩ := (RustCursor.all_runs env src control bodies).2.2 _ path
    obtain ⟨_,_,⟨site,valid⟩,_⟩ := frames s.pc List.mem_cons_self
    refine ⟨site,valid,fun u allowed => ⟨?_,(step site u _).mpr ⟨valid,rfl⟩⟩⟩
    rcases Cursor.progress run with ret|err|finish|wait|pause|⟨_,_,_,_,_,progress⟩
    · rw [active] at ret; contradiction
    · rw [active] at err; contradiction
    · rw [running] at finish; contradiction
    · rw [running] at wait; contradiction
    · rw [running] at pause; contradiction
    · exact (progress u allowed).1

#print axioms console
#print axioms accounted
#print axioms starts
#print axioms deadlock_free
end Omega.Synchronization.Compiler.Construction
