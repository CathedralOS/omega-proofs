import PsiRustService

namespace Omega.Synchronization.Compiler.RustCursor
open Hosted Hosted.Link Serial Mandatory
open ServiceWire (Profile)

-- A read and a write have the same dispatch fact. Keep the physical
-- slot, completion bit and declaration from the installed image.
def DescriptorRole (p : Profile) (id : Nat) : Prop :=
  (p = .console ∧ id = 10) ∨ ((p = .console ∨ p = .output) ∧ id = 11)

def DescriptorAt (p : Profile) (image : ByteArray) (table : Bindings)
    (pc : Cursor.PC) (id : Nat) : Prop :=
  DescriptorRole p id ∧
  SiteWire.instruction (some p) image pc = some (.slot id false) ∧
  table.lookup (Control.slotKey id false) = some (4,0) ∧
  (ServiceAdmission.policy p).lookup (Control.slotKey id false) = some (4,0) ∧
  ∃ wire, ServiceWire.decode? p image = some wire ∧
    wire.declarations[id-1]? =
      some ⟨id, id == 10, ServiceWire.demand p id, false, none⟩

private theorem grant_cases (p : Profile) :
    ∀ r ∈ ServiceAdmission.policy p, r.2.2 ≠ 0 ∨ r.2.1 = 253 ∨ r.2.1 = 5 ∨
      (r.2 = (4,0) ∧ ((p = .console ∧ r.1 = 20) ∨ ((p = .console ∨ p = .output) ∧ r.1 = 22))) := by
  cases p <;> decide

private theorem wait_row {code : Cursor.Code} {s : Cursor.Config}
    {u : Cursor.Choice} {a : Cursor.Action} (active : s.mode = .running)
    (wait : (Cursor.dispatch code u s a).mode = .outside) :
    ∃ r, a = .row r ∧ (Serial.decode r = .descriptor ∨ Serial.decode r = .timer) := by
  cases a with
  | row r =>
    refine ⟨r,rfl,?_⟩
    simp only [Cursor.dispatch, Cursor.effect] at wait
    cases h : Serial.decode r <;> simp [h,active,Cursor.call] at wait ⊢
    split at wait
    · simp at wait
    · split at wait <;> simp at wait
  | _ =>
    simp [Cursor.dispatch, Cursor.leave, Cursor.call, active] at wait <;>
      (split at wait <;> simp at wait)

private theorem new_wait {src : ByteArray} {code : Cursor.Code} {site : Vm.Site}
    {s t : Cursor.Config} {u : Cursor.Choice}
    (fresh : s.mode ≠ .outside) (advanced : step src code site u s = some t)
    (waiting : t.mode = .outside) :
    Vm.accepted code s.pc site = true ∧ s.stop = none ∧ s.mode = .running ∧
    u.sponsored = true ∧ u.failed = false ∧
    ∃ r, fetch src code s.pc site = some (.row r) ∧
      (Serial.decode r = .descriptor ∨ Serial.decode r = .timer) ∧ t = Cursor.effect code u s r := by
  unfold step at advanced
  obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp advanced
  obtain ⟨op,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨by simpa [guard,failure] using valid,?_⟩
  cases stop : s.stop with
  | some _ => simp [stop] at rest; subst t; contradiction
  | none =>
    refine ⟨rfl,?_⟩
    cases status : s.mode with
    | running =>
      cases paid : u.sponsored <;> cases failed : u.failed <;>
        simp [stop,status,paid,failed] at rest <;> subst t <;> try contradiction
      obtain ⟨r,rfl,kind⟩ := wait_row status waiting
      exact ⟨rfl,rfl,rfl,r,found,kind,rfl⟩
    | paused =>
      cases paid : u.sponsored <;> simp [stop,status,paid] at rest <;> subst t <;> contradiction
    | outside => contradiction
    | _ => simp [stop,status] at rest; subst t; contradiction

private theorem slot_wait {table : Bindings} {op : Control.Site} {r : Row}
    (act : Control.action table op = .row r)
    (kind : Serial.decode r = .descriptor ∨ Serial.decode r = .timer) :
    ∃ id exit, op = .slot id exit := by
  cases op <;> simp [Control.action] at act ⊢
  split at act
  next valid =>
    cases act
    rcases valid with rfl|rfl|rfl|rfl|rfl <;> simp [Serial.decode] at kind
  · contradiction

private theorem finite_row {p : Profile} {id : Nat} (role : DescriptorRole p id) :
    (ServiceWire.expected p)[id-1]? = some ⟨id,id == 10,ServiceWire.demand p id,false,none⟩ := by
  rcases role with ⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩ <;> decide

private theorem row_id {p : Profile} {id : Nat} {exit : Bool} {fact target : Nat} {r : Row}
    {table : Bindings}
    (bound : table.lookup (Control.slotKey id exit) = some (fact,target))
    (approved : (ServiceAdmission.policy p).lookup (Control.slotKey id exit) = some (fact,target))
    (act : Control.action table (.slot id exit) = .row r)
    (kind : Serial.decode r = .descriptor ∨ Serial.decode r = .timer) :
    exit = false ∧ DescriptorRole p id ∧ fact = 4 ∧ target = 0 ∧ r = (38,4) := by
  obtain ⟨_,_,rows,_⟩ := List.lookup_eq_some_iff.mp approved
  have member : (Control.slotKey id exit,fact,target) ∈ ServiceAdmission.policy p := by simp [rows]
  have choices := grant_cases _ _ member
  simp only [Control.action,Control.resolvedAction,bound] at act
  split at act
  · contradiction
  split at act
  · split at act
    · contradiction
    cases act
    simp only at choices
    rcases choices with bad | bad | rfl | ⟨eq,keys⟩
    · contradiction
    · contradiction
    · simp [Serial.decode] at kind
    cases eq
    rcases keys with ⟨prof,k⟩|⟨prof,k⟩
    · refine ⟨?_,Or.inl ⟨prof,?_⟩,rfl,rfl,rfl⟩ <;>
        cases exit <;> simp [Control.slotKey] at k ⊢ <;> omega
    · refine ⟨?_,Or.inr ⟨prof,?_⟩,rfl,rfl,rfl⟩ <;>
        cases exit <;> simp [Control.slotKey] at k ⊢ <;> omega
  · contradiction

-- Use a reply-free environment to characterize the first descriptor
-- in a run. An execution allowed here is allowed in every environment.
def noReplies : Environment := ⟨fun _ => False, by simp⟩

private theorem reply_choice {src : ByteArray} {code : Cursor.Code} {site : Vm.Site}
    {s : Cursor.Config} {u : Cursor.Choice} (active : s.mode ≠ .outside) :
    step src code site {u with reply := none} s = step src code site u s ∨
    ∃ t, step src code site {u with reply := some .outside} s = some t ∧ t.mode = .outside := by
  unfold step
  cases valid : Vm.accepted code s.pc site
  · exact Or.inl rfl
  simp [guard]
  cases found : fetch src code s.pc site with
  | none => exact Or.inl rfl
  | some op =>
    cases stop : s.stop with
    | some _ => exact Or.inl rfl
    | none =>
      cases mode : s.mode with
      | outside => contradiction
      | running =>
        cases paid : u.sponsored <;> cases ok : u.failed <;> try exact Or.inl rfl
        cases op with
        | row r =>
          simp only [Cursor.dispatch,Cursor.effect]
          cases kind : Serial.decode r <;> simp [kind]
        | _ => exact Or.inl rfl
      | _ => exact Or.inl rfl

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {source : ByteArray} {build : ServiceBuild.Project} {ms : List Control.Description}
    {vm : List Vm.Lowered} {published installed : ExitLinks.Links}
    {env : Environment} {s t : Cursor.Config} {site : Vm.Site} {u : Cursor.Choice}
    {plan : ServiceBuild.Plan}
    (src : check source = true) (control : Control.check c ms vm = true)
    (services : ServiceAdmission.check build q offers table ms published installed live = true)
    (plan_ok : ServiceBuild.extract build.source = some plan)
    (bodies : SiteWire.check (some (ServiceAdmission.profile plan)) q.bytes ms = true)

include src control services plan_ok bodies

private theorem granted {r : Row}
    (path : Reach source c env (Control.link table ms) s)
    (valid : Vm.accepted (Control.link table ms) s.pc site = true)
    (found : fetch source (Control.link table ms) s.pc site = some (.row r))
    (kind : Serial.decode r = .descriptor ∨ Serial.decode r = .timer) :
    r = (38,4) ∧ ∃ id, DescriptorAt (ServiceAdmission.profile plan) c.val.bytes table s.pc id := by
  obtain ⟨_,_,run⟩ := all_runs env src control bodies
  obtain ⟨op,read,_,actions,_⟩ := (run s path).1 s.pc (by simp)
  have act := Option.some.inj ((actions site valid).symm.trans found)
  obtain ⟨id,exit,rfl⟩ := slot_wait act kind
  obtain ⟨⟨⟨fact,target⟩, bound, approved⟩,_,_,_,_,_⟩ :=
    provider_at src control services plan_ok bodies path (pc := s.pc) (by simp) read
  obtain ⟨rfl,role,rfl,rfl,rfl⟩ := row_id bound approved act kind
  obtain ⟨e,issued,_,_,_⟩ := ServiceAdmission.coverage services
  have eq := Option.some.inj (issued.1.symm.trans plan_ok)
  obtain ⟨_,_,_,_,_,wire,fits,_,_⟩ := issued
  unfold ServiceAdmission.Evidence.kind at wire fits
  rw [eq] at wire fits
  have bytes := (Vm.run_safe ((reach_iff src).mp path)).2.1
  rw [bytes] at wire
  exact ⟨rfl,id,role,read,bound,approved,e.wire,wire,by rw [fits.2.2]; exact finite_row role⟩

-- Precisely the transitions that begin a wait. In particular the timer
-- choice cannot put a service worker to sleep.
theorem wait_step_iff (path : Reach source c env (Control.link table ms) s) :
    let code := Control.link table ms
    (s.mode ≠ .outside ∧ step source code site u s = some t ∧ t.mode = .outside) ↔
    Vm.accepted code s.pc site = true ∧ s.stop = none ∧ s.mode = .running ∧
    u.sponsored = true ∧ u.failed = false ∧ u.reply = some .outside ∧
    (∃ id, DescriptorAt (ServiceAdmission.profile plan) c.val.bytes table s.pc id) ∧
    t = { s with pc := s.pc.next, mode := .outside } := by
  dsimp only
  constructor
  · rintro ⟨fresh,advanced,waiting⟩
    obtain ⟨valid,stop,status,paid,ok,r,found,kind,rfl⟩ := new_wait fresh advanced waiting
    obtain ⟨rfl,slot⟩ := granted src control services plan_ok bodies path valid found kind
    cases reply : u.reply with
    | none => simp [Cursor.effect, Serial.decode, reply, status] at waiting
    | some value =>
      simp [Cursor.effect, Serial.decode, reply] at waiting
      subst value
      exact ⟨valid,stop,status,paid,ok,rfl,slot,by simp [Cursor.effect,Serial.decode,reply]⟩
  · rintro ⟨valid,stop,status,paid,ok,reply,⟨id,role,read,_,_,_⟩,rfl⟩
    have found := (provider_at src control services plan_ok bodies path
      (pc := s.pc) (by simp) read).2.2.2.2.2 site valid
    have dispatch : Control.action (ServiceAdmission.policy (ServiceAdmission.profile plan))
        (.slot id false) = .row (38,4) := by
      rcases role with ⟨p,rfl⟩|⟨p|p,rfl⟩ <;> rw [p] <;> decide
    rw [dispatch] at found
    simp [step,guard,valid,found,stop,status,paid,ok,Cursor.dispatch,Cursor.effect,Serial.decode,reply]

-- The cursor is already at the successor of the descriptor site while
-- the host is pending. Additional pending replies leave the whole state
-- unchanged, so even after arbitrary delay we recover the same source.
theorem wait_origin (path : Reach source c env (Control.link table ms) s)
    (waiting : s.mode = .outside) :
    let code := Control.link table ms
    s.stop = none ∧ env.descriptor .outside ∧
    ∃ before site u id,
      Reach source c env code before ∧ before.stop = none ∧ before.mode = .running ∧
      Cursor.Permitted env c.val.bodies before u ∧
      Vm.accepted code before.pc site = true ∧ u.sponsored = true ∧
      u.failed = false ∧ u.reply = some .outside ∧
      step source code site u before = some s ∧
      s = { before with pc := before.pc.next, mode := .outside } ∧
      DescriptorAt (ServiceAdmission.profile plan) c.val.bytes table before.pc id := by
  dsimp only
  induction path with
  | start => contradiction
  | @next before after site u path allowed advanced ih =>
    by_cases pending : before.mode = .outside
    · have h := ih pending
      have taken := (((all_runs env src control bodies).2.2 before path).2.1 site u after).mp advanced
      have same : after = before := by
        have effect := taken.2
        cases reply : u.reply with
        | none => simpa [Cursor.step,h.1,pending,reply] using effect.symm
        | some value =>
          simp [Cursor.step,h.1,pending,reply] at effect
          subst after
          change value = .outside at waiting
          rw [waiting,← pending,← h.1]
      exact same.symm ▸ h
    · obtain ⟨valid,stop,status,paid,ok,reply,⟨id,slot⟩,eq⟩ :=
        (wait_step_iff src control services plan_ok bodies path).mp ⟨pending,advanced,waiting⟩
      exact ⟨by rw [eq]; exact stop,allowed.1 _ reply,before,site,u,id,path,stop,status,allowed,
        valid,paid,ok,reply,advanced,eq,slot⟩

-- A reachable descriptor under an environment permitting a pending reply
-- is both necessary and sufficient. The converse constructs a legal choice.
theorem waits_iff :
    let code := Control.link table ms
    (∃ s, Reach source c env code s ∧ s.mode = .outside) ↔
    env.descriptor .outside ∧ ∃ before id,
      Reach source c env code before ∧ before.stop = none ∧ before.mode = .running ∧
      DescriptorAt (ServiceAdmission.profile plan) c.val.bytes table before.pc id := by
  dsimp only
  constructor
  · rintro ⟨s,path,waiting⟩
    obtain ⟨_,host,before,_,_,id,prior,stop,status,_,_,_,_,_,_,_,slot⟩ :=
      wait_origin src control services plan_ok bodies path waiting
    exact ⟨host,before,id,prior,stop,status,slot⟩
  · rintro ⟨host,before,id,path,stop,status,slot⟩
    obtain ⟨site,valid⟩ := (provider_at src control services plan_ok bodies path
      (pc := before.pc) (by simp) slot.2.1).2.2.2.2.1
    let choice : Cursor.Choice := ⟨true,false,false,false,some .outside,none,0⟩
    have allowed : Cursor.Permitted env c.val.bodies before choice := by
      simp [choice,Cursor.Permitted,host]
    have transition := (wait_step_iff (site := site) (u := choice)
      (t := { before with pc := before.pc.next, mode := .outside })
      src control services plan_ok bodies path).mpr ⟨valid,stop,status,rfl,rfl,rfl,⟨id,slot⟩,rfl⟩
    exact ⟨_,.next path allowed transition.2.1,transition.2.2⟩

-- The possibility of a wait does not depend on assumptions about any
-- earlier host response. Either we can replay the prefix without replies,
-- or we have already reached a descriptor without any earlier reply.
private theorem before_reply (path : Reach source c env (Control.link table ms) s) :
    let code := Control.link table ms
    Reach source c noReplies code s ∨ ∃ before id,
      Reach source c noReplies code before ∧ before.stop = none ∧ before.mode = .running ∧
      DescriptorAt (ServiceAdmission.profile plan) c.val.bytes table before.pc id := by
  dsimp only
  induction path with
  | start ok => exact Or.inl (.start ok)
  | @next before after site u path allowed advanced ih =>
    rcases ih with prior | first
    · have active : before.mode ≠ .outside :=
        fun waiting => (wait_origin src control services plan_ok bodies prior waiting).2.1
      rcases reply_choice (src := source) (code := Control.link table ms) (site := site)
          (u := u) active with same | ⟨candidate,taken,waiting⟩
      · exact Or.inl (.next (u := {u with reply := none}) prior
          ⟨fun _ h => by contradiction,allowed.2⟩ (same.trans advanced))
      · obtain ⟨_,stop,status,_,_,_,⟨id,slot⟩,_⟩ :=
          (wait_step_iff src control services plan_ok bodies prior).mp ⟨active,taken,waiting⟩
        exact Or.inr ⟨before,id,prior,stop,status,slot⟩
    · exact Or.inr first

theorem first_wait_iff :
    let code := Control.link table ms
    (∃ s, Reach source c env code s ∧ s.mode = .outside) ↔
    env.descriptor .outside ∧ ∃ before id,
      Reach source c noReplies code before ∧ before.stop = none ∧ before.mode = .running ∧
      DescriptorAt (ServiceAdmission.profile plan) c.val.bytes table before.pc id := by
  refine Iff.trans (waits_iff src control services plan_ok bodies) ?_
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨before,id,path,stop,status,slot⟩
    rcases before_reply src control services plan_ok bodies path with here|first
    · exact ⟨before,id,here,stop,status,slot⟩
    · exact first
  · rintro ⟨before,id,path,stop,status,slot⟩
    refine ⟨before,id,?_,stop,status,slot⟩
    clear stop status slot
    induction path with
    | start ok => exact .start ok
    | next _ permitted advanced ih =>
      exact .next ih ⟨fun r eq => False.elim (permitted.1 r eq),permitted.2⟩ advanced

#print axioms wait_step_iff
#print axioms wait_origin
#print axioms waits_iff
#print axioms first_wait_iff

end Omega.Synchronization.Compiler.RustCursor
