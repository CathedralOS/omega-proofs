import PsiCliOrdinary

namespace Omega.Synchronization.Compiler.CliFlow

-- A cut comprises successful branches, not blocks containing a check.
-- Include both error and unwind edges in the graph. A caller proposes a
-- region reachable without crossing the cut. Soundness needs only closure.
abbrev Edge := Nat × Nat
structure Graph where
  entry : Nat
  edges : List Edge
  effects : List Nat

structure Cut where
  pass : List Edge
  prior : Std.HashSet Nat

def separates (g : Graph) (c : Cut) : Bool :=
  !c.pass.isEmpty && c.pass.all (g.edges.contains ·) && c.prior.contains g.entry &&
    g.effects.all (fun dest => !c.prior.contains dest) &&
    g.edges.all (fun e => !c.prior.contains e.1 || c.pass.contains e || c.prior.contains e.2)

-- The witness path need not be executable. It prevents a cut being
-- accepted just because the extractor disconnected the guest call.
inductive Path (g : Graph) (allowed : Edge → Prop) : Nat → Prop where
  | start : Path g allowed g.entry
  | move {a b} : Path g allowed a → (a,b) ∈ g.edges → allowed (a,b) → Path g allowed b

variable {g : Graph} {c : Cut} {pc : Nat} {allowed : Edge → Prop}

theorem dominates (checked : separates g c = true) (path : Path g allowed pc)
    (effect : pc ∈ g.effects) : ∃ e ∈ c.pass, allowed e := by
  simp only [separates,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at checked
  have h : c.prior.contains pc = true ∨ ∃ e ∈ c.pass, allowed e := by
    clear effect
    induction path with
    | start => exact .inl checked.1.1.2
    | @move a b _ edge ok ih =>
      rcases ih with prior | hit
      · have closed := checked.2 (a,b) edge
        simp only [prior,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at closed
        exact closed.elim (fun mem => .inr ⟨_,mem,ok⟩) Or.inl
      · exact .inr hit
  exact h.resolve_left (by simp [checked.1.2 pc effect])

def follows (g : Graph) (src : Nat) : List Nat → Nat → Bool
  | [], dest => src == dest
  | mid::rest, dest => g.edges.contains (src,mid) && follows g mid rest dest

theorem reaches {chain : List Nat} (ok : follows g g.entry chain pc = true) :
    Path g (fun _ => True) pc := by
  suffices aux : ∀ i, Path g (fun _ => True) i → follows g i chain pc = true →
      Path g (fun _ => True) pc from aux _ .start ok
  clear ok
  induction chain with
  | nil => intro i path last; simp [follows] at last; exact last ▸ path
  | cons next rest ih =>
    intro i path h
    simp only [follows,Bool.and_eq_true,List.contains_iff_mem] at h
    exact ih _ (.move path h.1 trivial) h.2

-- Build a candidate region by exploring successors. The proof above does
-- not rely on the traversal, the fuel bound or a minimality property.
def cut (g : Graph) (pass : List Edge) : Cut := Id.run do
  let mut next : Std.HashMap Nat (List Nat) := {}
  for e in g.edges do
    if !pass.contains e then next := next.insert e.1 (e.2 :: next.getD e.1 [])
  let mut seen : Std.HashSet Nat := {}
  let mut work := [g.entry]
  for _ in [:g.edges.length+1] do
    let x :: xs := work | break
    work := xs
    if !seen.contains x then
      seen := seen.insert x
      work := next.getD x [] ++ work
  return ⟨pass,seen⟩

-- Readmission, adapter binding and construction of Invocation are
-- separate branches. None is placed on the guest entry itself.
structure Route where
  graph : Graph
  supply : Cut
  binding : Cut
  serial : Cut
  witness : List Nat
  destination : Nat

def check (r : Route) : Bool :=
  separates r.graph r.supply && separates r.graph r.binding && separates r.graph r.serial &&
  r.graph.effects.contains r.destination &&
  follows r.graph r.graph.entry r.witness r.destination

open Hosted Serial CliPreflight CliRust CliOrdinary

def fresh (pub : ByteArray) (f : Frame) : Bool :=
  (CliCode.decode pub).toOption.any fun p => CliSupplies.readmit pub p f.supplied

def captured (pub : ByteArray) (f : Frame) : Option View :=
  (CliCode.decode pub).toOption.bind fun p => project pub p f

-- The selection branch compares the installation with retained providers
-- from an arbitrary terminating Rust reach iteration. Adapter binding
-- operates on that actual roster. Neither decision consults the ticket
-- or runs the independent checker to supply its expected answers.
def Selected (pub : ByteArray) (f : Frame) : Prop :=
  ∃ p gs, CliCode.decode pub = .ok p ∧ CliClosure.groups pub p = some gs ∧
    CliClosure.Settles (CliClosure.advance p gs) [] f.supplied.checked

def Bound (pub : ByteArray) (f : Frame) : Prop :=
  ∃ p, CliCode.decode pub = .ok p ∧
    CliSupplies.assemble pub p f.supplied.checked = some f.supplied

theorem combine {src pub lock pin} {t : Ticket src pub lock pin}
    (proof : CliSupplies.Checked t) {f : Frame}
    (selection : Selected pub f) (bound : Bound pub f) :
    fresh pub f = true := by
  obtain ⟨p,gs,read,groups,iteration⟩ := selection
  obtain ⟨q,loaded,assembled⟩ := bound
  cases Except.ok.inj (t.decoded.symm.trans read)
  cases Except.ok.inj (t.decoded.symm.trans loaded)
  have calculated := proof.found
  obtain ⟨xs,done,_⟩ := Option.bind_eq_some_iff.mp calculated
  have closed := done
  simp [CliClosure.resolve,groups] at closed
  have same := CliClosure.unique (CliClosure.settled closed) iteration
  simp [fresh,t.decoded,Except.toOption,CliSupplies.readmit,CliSupplies.agrees,
    CliSupplies.fresh,CliClosure.resolve,groups,closed,same,assembled]

-- Interpret the three branch results. All other choices, including
-- unwinding, are unrestricted. Neither branch refers to a ticket.
def permits (r : Route) (pub : ByteArray) (f : Frame) (live : Nat → Bool) (e : Edge) : Prop :=
  (e ∈ r.supply.pass → Selected pub f) ∧
  (e ∈ r.binding.pass → Bound pub f) ∧
  (e ∈ r.serial.pass → (captured pub f).any (CliInvocation.prepare · live) = true)

def Arrives (r : Route) (pub : ByteArray) (f : Frame) (live : Nat → Bool) : Prop :=
  ∃ site ∈ r.graph.effects, Path r.graph (permits r pub f live) site

variable {r : Route} {src pub lock pin} {t : Ticket src pub lock pin}
    {f : Frame} {live : Nat → Bool} {env : Environment} {inputs : CliInputs.Sources}
    {s : Cursor.Config}

theorem guards (proof : CliSupplies.Checked t) (verified : check r = true) (arrives : Arrives r pub f live) :
    fresh pub f = true ∧ (captured pub f).any (CliInvocation.prepare · live) = true := by
  obtain ⟨site,effect,path⟩ := arrives
  simp only [check,Bool.and_eq_true] at verified
  obtain ⟨_,hit,success⟩ := dominates verified.1.1.1.1 path effect
  obtain ⟨_,bind,doneBind⟩ := dominates verified.1.1.1.2 path effect
  obtain ⟨_,done,ready⟩ := dominates verified.1.1.2 path effect
  exact ⟨combine proof (success.1 hit) (doneBind.2.1 bind),ready.2.2 done⟩

theorem receiver (proof : CliSupplies.Checked t)
    (verified : check r = true) (arrives : Arrives r pub f live) :
    ∃ v, captured pub f = some v ∧ receive pub f = some v ∧
      CliInvocation.receiver t v = true ∧ CliInvocation.prepare v live = true := by
  obtain ⟨ok,serial⟩ := guards proof verified arrives
  generalize found : captured pub f = actual at serial
  obtain _ | v := actual
  · contradiction
  have checked : CliInvocation.prepare v live = true := serial
  have same : receive pub f = some v := by
    simp [fresh,t.decoded,Except.toOption] at ok
    simp [captured,t.decoded,Except.toOption] at found
    simp [receive,t.decoded,Except.toOption,ok,guard,found]
  exact ⟨v,rfl,same,(CliOrdinary.before proof same).2,checked⟩

-- Start at any call site reached by the host, with whatever the instance
-- captured. Do not require the calculated receiver or even serial.prepare
-- here. Resume never reselects the provider or captures another instance.
inductive Run (r : Route) (selector pub : ByteArray) (f : Frame) (live : Nat → Bool)
    (env : Environment) : Cursor.Config → Prop where
  | first {v} : Arrives r pub f live → captured pub f = some v →
      Run r selector pub f live env (Cursor.initial (CliInvocation.code v) v.installation.entry)
  | resume {v s u site state} : Run r selector pub f live env s → captured pub f = some v →
      Cursor.Permitted env v.installation.bodies s u →
      RustCursor.step selector (CliInvocation.code v) site u s = some state →
      Run r selector pub f live env state

theorem refines (proof : CliSupplies.Checked t) (verified : check r = true)
    {selector} (path : Run r selector pub f live env s) :
    captured pub f = receive pub f ∧ CliOrdinary.Run selector pub (some f) live env s := by
  induction path with
  | first arrives actual =>
    obtain ⟨v,found,same,_,checked⟩ := receiver proof verified arrives
    cases Option.some.inj (found.symm.trans actual)
    exact ⟨found.trans same.symm,.start same checked⟩
  | resume _ actual permits advanced ih =>
    exact ⟨ih.1,.next ih.2 (ih.1.symm.trans actual) permits advanced⟩

theorem deadlock_free (proof : CliSupplies.Checked t) (verified : check r = true)
    (sources : CliInputs.check inputs = true) (path : Run r inputs.selector pub f live env s) :
    captured pub f = some (expected t) ∧ CliInvocation.receiver t (expected t) = true ∧
    CliRust.admit t inputs (captured pub f) = true ∧
    s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨same,run⟩ := refines proof verified path
  obtain ⟨_,v,frame,_,received,checked,admitted,rfl,safe⟩ := CliOrdinary.mandatory proof sources run
  cases Option.some.inj frame
  rw [same,received]
  exact ⟨rfl,checked,admitted,safe⟩

-- A real checked installation can cross all the marked edges. The path
-- witness rules out a disconnected graph or unsatisfiable guard model.
theorem enabled (proof : CliSupplies.Checked t) (verified : check r = true)
    (env : Environment) (selector : ByteArray) :
    Run r selector pub (initial proof) t.plan.live.contains env
      (Cursor.initial (CliInvocation.code (expected t)) (expected t).installation.entry) := by
  have ready : fresh pub (initial proof) = true := by
    simp [fresh,t.decoded,Except.toOption,initial,CliSupplies.readmit,CliSupplies.agrees,proof.found]
  have view : captured pub (initial proof) = some (expected t) := by
    have inst := CliOrdinary.installed proof
    simp [fresh,t.decoded,Except.toOption] at ready
    simpa [captured,receive,t.decoded,Except.toOption,ready,guard] using inst
  simp only [check,Bool.and_eq_true,List.contains_iff_mem] at verified
  refine .first ⟨_,verified.1.2,?_⟩ view
  have calculated := proof.found
  obtain ⟨xs,done,assembled⟩ := Option.bind_eq_some_iff.mp calculated
  obtain ⟨gs,groups,closed⟩ := Option.bind_eq_some_iff.mp done
  have same : proof.supplies.checked = xs := by
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp assembled
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
    exact (congrArg CliSupplies.Installation.checked (Option.some.inj last)).symm
  have selected : Selected pub (initial proof) :=
    ⟨_,_,t.decoded,groups,by simp [initial,same]; exact CliClosure.settled closed⟩
  have bound : Bound pub (initial proof) := ⟨_,t.decoded,by simpa [initial,same] using assembled⟩
  have reach := reaches verified.2
  generalize r.destination = dest at reach ⊢
  induction reach with
  | start => exact .start
  | move _ edge _ ih =>
    exact .move ih edge ⟨fun _ => selected,fun _ => bound,
      fun _ => by simp [view,CliInvocation.enabled]⟩

#print axioms combine
#print axioms guards
#print axioms receiver
#print axioms refines
#print axioms deadlock_free
#print axioms enabled
#print axioms dominates
#print axioms reaches
end Omega.Synchronization.Compiler.CliFlow
