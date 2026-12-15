import PsiCertified

namespace Omega.Synchronization.Compiler.Cursor
open Hosted Hosted.Link Serial

-- The cursor consumes canonical operations and terminators. A slow path
-- with no independently known action is opaque, even in a dormant block.
inductive Action where
  | localOp
  | call (id : Nat)
  | bound (target : Nat) (tailCall : Bool)
  | unbound (slot : Nat)
  | jump (edge block : Nat)
  | branch (yesEdge yesBlock noEdge noBlock : Nat)
  | casesOnValue (arms : List (Nat × Nat))
  | ret
  | retUnit
  | row (r : Serial.Row)
  | abort
  | opaque
  deriving DecidableEq, Repr

structure Block where
  id : Nat
  ops : List Action
  deriving DecidableEq, Repr

structure Machine where
  id : Nat
  entry : Nat
  blocks : List Block
  deriving DecidableEq, Repr

abbrev Code := List Machine

structure PC where
  machine : Nat
  block : Nat
  index : Nat
  deriving DecidableEq, Repr

def PC.next (pc : PC) : PC := { pc with index := pc.index + 1 }
def PC.atBlock (pc : PC) (block : Nat) : PC := ⟨pc.machine, block, 0⟩

def enter (code : Code) (id : Nat) : PC :=
  ⟨id, ((code.find? (·.id == id)).map Machine.entry).getD 0, 0⟩

def fetch (code : Code) (pc : PC) : Option Action := do
  let owner ← code.find? (·.id == pc.machine)
  let block ← owner.blocks.find? (·.id == pc.block)
  block.ops[pc.index]?

def ready (code : Code) (pc : PC) : Bool := (fetch code pc).isSome

-- Only an exit or a transfer can end a block. An operation must
-- have a continuation even when its result depends on a host response.
def ends : Action → Bool
  | .bound _ tailCall => tailCall
  | .jump .. | .branch .. | .casesOnValue .. | .ret | .retUnit | .abort => true
  | .row r => decide (r = (38, 5) ∨ r = (38, 3))
  | _ => false

def allowed (code : Code) (b : Body) (pc : PC) : Action → Bool
  | .localOp => decide ((0,0) ∈ b.rows) && ready code pc.next
  | .unbound _ => decide ((38,253) ∈ b.rows) && ready code pc.next
  | .call id => decide (id ∈ b.calls) && ready code (enter code id) && ready code pc.next
  | .bound target tailCall =>
    decide ((38, if tailCall then 3 else 2) ∈ b.rows) && decide (target ∈ b.calls) &&
      ready code (enter code target) && (tailCall || ready code pc.next)
  | .casesOnValue arms =>
    !arms.isEmpty && arms.all fun arm => ready code (pc.atBlock arm.2)
  | .jump _ target => ready code (pc.atBlock target)
  | .branch _ yes _ no => ready code (pc.atBlock yes) && ready code (pc.atBlock no)
  | .ret | .retUnit | .abort => true
  | .row r =>
      decide (r ∈ b.rows) && decide (r ≠ (111,10)) &&
      match decode r with
      | .unknown | .declaration => false
      | .exit => true
      | .provider => decide (r = (38,3)) || ready code pc.next
      | _ => ready code pc.next
  | .opaque => false

def checkBlock (code : Code) (b : Body) (block : Block) : Bool :=
  !block.ops.isEmpty && (List.range block.ops.length).all fun i =>
    match block.ops[i]? with
    | none => false
    | some a => decide (ends a = decide (i + 1 = block.ops.length)) &&
        allowed code b ⟨b.id, block.id, i⟩ a

-- The roster, entry block and all successor locations are checked before
-- dispatch. A valid action in a different machine cannot justify this site.
def admit (bodies : List Body) (code : Code) : Bool :=
  decide (code.map Machine.id = bodies.map Body.id) &&
  (!code.isEmpty && decide (code.map Machine.id).Nodup) &&
  code.all fun m =>
    ready code (enter code m.id) && decide (m.blocks.map Block.id).Nodup &&
    bodies.any fun b =>
      decide (b.id = m.id) && b.calls.all (fun id => ready code (enter code id)) &&
      m.blocks.all (checkBlock code b)

variable {bodies : List Body} {code : Code} {pc : PC} {a : Action}

theorem checked_fetch (ok : admit bodies code = true) (atPC : fetch code pc = some a) :
    ∃ b ∈ bodies, b.id = pc.machine ∧ (∀ t ∈ b.calls, ready code (enter code t) = true) ∧
      allowed code b pc a = true := by
  unfold fetch at atPC
  cases mo : code.find? (·.id == pc.machine) with
  | none => simp [mo] at atPC
  | some m =>
    cases bo : m.blocks.find? (·.id == pc.block) with
    | none => simp [mo,bo] at atPC
    | some block =>
      have machineId : m.id = pc.machine := by simpa using List.find?_some mo
      have blockId : block.id = pc.block := by simpa using List.find?_some bo
      have site : block.ops[pc.index]? = some a := by simpa [mo, bo] using atPC
      have bounds := (List.getElem?_eq_some_iff.mp site).choose
      have good := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 m (List.mem_of_find?_eq_some mo)
      obtain ⟨b, member, same⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp good).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at same
      have checked := List.all_eq_true.mp same.2 block (List.mem_of_find?_eq_some bo)
      have point := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp checked).2 pc.index
        (List.mem_range.mpr bounds)
      rw [site] at point
      have legal := ((Bool.and_eq_true _ _).mp point).2
      rw [same.1.1, machineId, blockId] at legal
      exact ⟨b, member, same.1.1.trans machineId, List.all_eq_true.mp same.1.2, legal⟩

theorem opaque_refused (atPC : fetch code pc = some .opaque) : admit bodies code = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, _, _, impossible⟩ := checked_fetch ok atPC
  contradiction

theorem entry_ready (ok : admit bodies code = true) {id : Nat}
    (mem : id ∈ bodies.map Body.id) : ready code (enter code id) = true := by
  unfold admit at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  rw [← ok.1.1] at mem
  obtain ⟨m, found, rfl⟩ := List.mem_map.mp mem
  exact (ok.2 m found).1.1

inductive Stop where
  | returned | executionError | badCode
  deriving DecidableEq, Repr

structure Config where
  pc : PC
  saved : List PC
  mode : State
  stop : Option Stop := none
  deriving DecidableEq

def Config.stack (s : Config) : List Nat := s.pc.machine :: s.saved.map PC.machine

def initial (code : Code) (entry : Nat) : Config :=
  ⟨enter code entry, [], .running, none⟩

-- The instruction can fail on data, choose any arm, exhaust its
-- sponsor or receive an external reply. No execution trace is an input.
structure Choice where
  sponsored : Bool
  takeYes : Bool
  failed : Bool
  timerPending : Bool
  reply : Option State
  provider : Option Nat
  caseIndex : Nat := 0
  deriving DecidableEq

-- A real installation fixes the exact slot at a call. This overapproximation
-- permits any edge of the current installed body, including recursive edges.
-- External waits may last forever. A missing reply cannot authorize reentry.
def Permitted (env : Environment) (bodies : List Body) (s : Config) (u : Choice) : Prop :=
  (∀ r, u.reply = some r → env.descriptor r) ∧
  (∀ t, u.provider = some t → ∀ b ∈ bodies, b.id = s.pc.machine → t ∈ b.calls)

def call (code : Code) (s : Config) (target : Nat) : Config :=
  { s with pc := enter code target, saved := s.pc.next :: s.saved }

def leave (s : Config) : Config :=
  match s.saved with
  | [] => { s with stop := some .returned }
  | caller :: rest => { s with pc := caller, saved := rest }

def effect (code : Code) (u : Choice) (s : Config) (r : Row) : Config :=
  match decode r with
  | .localStep => { s with pc := s.pc.next }
  | .provider =>
    match u.provider with
    | none => { s with stop := some .executionError }
    | some t =>
      if r = (38,3) then { s with pc := enter code t } else call code s t
  | .descriptor =>
    match u.reply with
    | none => { s with stop := some .executionError }
    | some status => { s with pc := s.pc.next, mode := status }
  | .timer => { s with pc := s.pc.next, mode := if u.timerPending then .outside else .running }
  | .exit => { s with mode := .finished }
  | .unknown | .declaration => { s with stop := some .badCode }

def dispatch (code : Code) (u : Choice) (s : Config) : Action → Config
  | .localOp => { s with pc := s.pc.next }
  | .call id => call code s id
  | .bound target tailCall =>
    if tailCall then { s with pc := enter code target } else call code s target
  | .casesOnValue arms =>
    match arms[u.caseIndex]? with
    | none => { s with stop := some .executionError }
    | some arm => { s with pc := s.pc.atBlock arm.2 }
  | .jump _ target => { s with pc := s.pc.atBlock target }
  | .branch _ yes _ no => { s with pc := s.pc.atBlock (if u.takeYes then yes else no) }
  | .ret | .retUnit => leave s
  | .row r => effect code u s r
  -- A forced dispatch fails closed. The execution proof below rules
  -- out fetching an unbound slot, even before such a failure.
  | .unbound _ | .abort => { s with stop := some .executionError }
  | .opaque => { s with stop := some .badCode }

def step (code : Code) (u : Choice) (s : Config) : Config :=
  if s.stop.isSome then s else
  match s.mode with
  | .running =>
    if !u.sponsored then { s with mode := .paused } else
    match fetch code s.pc with
    | none => { s with stop := some .badCode }
    | some op =>
      if u.failed then { s with stop := some .executionError }
      else dispatch code u s op
  | .paused => if u.sponsored then { s with mode := .running } else s
  | .outside => match u.reply with
    | none => s
    | some status => { s with mode := status }
  | .finished | .internal | .reentered => s

def Valid (code : Code) (s : Config) : Prop :=
  ready code s.pc = true ∧ (∀ pc ∈ s.saved, ready code pc = true) ∧
    s.stop ≠ some .badCode

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
  {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {env : Environment} {s : Config} {u : Choice}

def Refines (c : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (env : Environment) (s t : Config) : Prop :=
  (s.stack = t.stack ∧ s.mode = t.mode) ∨
    Mandatory.Step c env s.stack s.mode t.stack t.mode

private theorem unchanged (ok : Valid code s) :
    Valid code s ∧ Refines c env s s := ⟨ok, .inl ⟨rfl, rfl⟩⟩

private theorem fail (ok : Valid code s) :
    let t := { s with stop := some Stop.executionError }
    Valid code t ∧ Refines c env s t :=
  ⟨⟨ok.1, ok.2.1, by simp⟩, .inl ⟨rfl, rfl⟩⟩

private theorem invoke {b : Body} {target : Nat} (valid : Valid code s)
    (active : s.mode = .running) (member : b ∈ c.val.bodies) (owner : b.id = s.pc.machine)
    (edge : target ∈ b.calls) (destination : ready code (enter code target) = true)
    (resume : ready code s.pc.next = true) :
    Valid code (call code s target) ∧ Refines c env s (call code s target) := by
  refine ⟨⟨destination, ?_, valid.2.2⟩, .inr ?_⟩
  · intro pc atPC
    rcases List.mem_cons.mp atPC with rfl | old
    · exact resume
    · exact valid.2.1 pc old
  · change Mandatory.Step c env (s.pc.machine :: s.saved.map PC.machine) s.mode
      (target :: s.pc.machine :: s.saved.map PC.machine) s.mode
    rw [active, ← owner]
    exact .call member edge

private theorem pop (valid : Valid code s) (active : s.mode = .running) :
    Valid code (leave s) ∧ Refines c env s (leave s) := by
  unfold leave
  cases back : s.saved with
  | nil =>
    exact ⟨⟨valid.1, by simp, by simp⟩, .inl ⟨by simp [Config.stack, back],rfl⟩⟩
  | cons caller rest =>
    have stack := valid.2.1
    rw [back] at stack
    refine ⟨⟨stack _ (.head _), fun pc h => stack _ (.tail _ h), valid.2.2⟩, .inr ?_⟩
    change Mandatory.Step c env s.stack s.mode (caller.machine :: rest.map PC.machine) s.mode
    rw [active, Config.stack, back, List.map_cons]
    exact .leave

private theorem row_step {b : Body} {r : Row} {status : State}
    (active : s.mode = .running) (member : b ∈ c.val.bodies)
    (owner : b.id = s.pc.machine) (site : r ∈ b.rows)
    (target : targets env (decode r) status) :
    Mandatory.Step c env s.stack s.mode s.stack status := by
  rw [Config.stack, active, ← owner]
  exact .row member site target

private theorem row_refines {b : Body} {r : Row}
    (valid : Valid code s) (active : s.mode = .running) (permitted : Permitted env c.val.bodies s u)
    (member : b ∈ c.val.bodies) (owner : b.id = s.pc.machine)
    (targetsReady : ∀ t ∈ b.calls, ready code (enter code t) = true)
    (legal : allowed code b s.pc (.row r) = true) :
    Valid code (effect code u s r) ∧ Refines c env s (effect code u s r) := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at legal
  obtain ⟨⟨site, _⟩, siteOK⟩ := legal
  unfold effect
  cases kind : decode r <;> rw [kind] at siteOK
  case unknown => contradiction
  case declaration => contradiction
  case localStep =>
    refine ⟨⟨siteOK, valid.2.1, valid.2.2⟩, .inr ?_⟩
    exact row_step active member owner site (by simp [kind, targets, active])
  case provider =>
    cases h : u.provider with
    | none => exact fail valid
    | some target =>
      have edge := permitted.2 target h b member owner
      have destination := targetsReady _ edge
      simp only
      split
      · refine ⟨⟨destination, valid.2.1, valid.2.2⟩, .inr ?_⟩
        change Mandatory.Step c env s.stack s.mode (target :: s.saved.map PC.machine) s.mode
        rw [Config.stack, active, ← owner]
        exact .transfer member edge
      · apply invoke valid active member owner edge destination
        rename_i notExit
        simpa [notExit] using siteOK
  case descriptor =>
    cases h : u.reply with
    | none => exact fail valid
    | some status =>
      refine ⟨⟨siteOK, valid.2.1, valid.2.2⟩, .inr ?_⟩
      exact row_step (status := status) active member owner site (by
        rw [kind]; unfold targets
        exact permitted.1 status h)
  case timer =>
    refine ⟨⟨siteOK, valid.2.1, valid.2.2⟩, .inr ?_⟩
    exact row_step (status := if u.timerPending then .outside else .running)
      active member owner site (by rw [kind]; unfold targets; cases u.timerPending <;> simp)
  case exit =>
    refine ⟨⟨valid.1, valid.2.1, valid.2.2⟩, .inr ?_⟩
    exact row_step (status := .finished) active member owner site (by simp [kind, targets])

theorem dispatch_refines (ok : admit c.val.bodies code = true)
    (valid : Valid code s) (active : s.mode = .running)
    (permitted : Permitted env c.val.bodies s u) (atPC : fetch code s.pc = some a) :
    Valid code (dispatch code u s a) ∧ Refines c env s (dispatch code u s a) := by
  obtain ⟨b, member, owner, targetsReady, legal⟩ := checked_fetch ok atPC
  cases a with
  | «opaque» => contradiction
  | unbound _ | abort => exact fail valid
  | localOp =>
    exact ⟨⟨((Bool.and_eq_true _ _).mp legal).2, valid.2.1, valid.2.2⟩, .inl ⟨rfl, rfl⟩⟩
  | jump =>
    exact ⟨⟨legal, valid.2.1, valid.2.2⟩, .inl ⟨rfl, rfl⟩⟩
  | branch yesEdge yes noEdge no =>
    simp only [allowed, Bool.and_eq_true] at legal
    have bounds := legal
    refine ⟨⟨?_, valid.2.1, valid.2.2⟩, .inl ⟨rfl,rfl⟩⟩
    cases h : u.takeYes
    · simpa [dispatch, h] using bounds.2
    · simpa [dispatch, h] using bounds.1
  | casesOnValue arms =>
    simp only [allowed, Bool.and_eq_true] at legal
    rw [dispatch]
    cases selected : arms[u.caseIndex]? with
    | none => exact fail valid
    | some arm =>
      have found := List.all_eq_true.mp legal.2 arm (List.mem_of_getElem? selected)
      exact ⟨⟨found, valid.2.1, valid.2.2⟩, .inl ⟨rfl, rfl⟩⟩
  | bound target tailCall =>
    simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at legal
    obtain ⟨⟨⟨_, edge⟩, destination⟩, continuation⟩ := legal
    cases tailCall with
    | false =>
      exact invoke valid active member owner edge destination (by simpa using continuation)
    | true =>
      refine ⟨⟨destination, valid.2.1, valid.2.2⟩, .inr ?_⟩
      change Mandatory.Step c env s.stack s.mode (target :: s.saved.map PC.machine) s.mode
      rw [Config.stack, active, ← owner]
      exact .transfer member edge
  | call target =>
    simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at legal
    exact invoke valid active member owner legal.1.1 legal.1.2 legal.2
  | ret | retUnit => exact pop valid active
  | row r => exact row_refines valid active permitted member owner targetsReady legal

theorem step_refines (ok : admit c.val.bodies code = true)
    (valid : Valid code s) (permitted : Permitted env c.val.bodies s u) :
    Valid code (step code u s) ∧ Refines c env s (step code u s) := by
  unfold step
  split
  · exact unchanged valid
  cases mode : s.mode with
  | running =>
    simp only
    split
    · refine ⟨⟨valid.1, valid.2.1, valid.2.2⟩, .inr ?_⟩
      rw [mode]
      exact .pause
    obtain ⟨op, atPC⟩ := Option.isSome_iff_exists.mp valid.1
    rw [atPC]
    simp only
    split
    · simpa [mode] using fail (c := c) (env := env) valid
    · exact dispatch_refines ok valid mode permitted atPC
  | paused =>
    simp only
    split
    · refine ⟨⟨valid.1, valid.2.1, valid.2.2⟩, .inr ?_⟩
      rw [mode]
      exact .resume
    · exact unchanged valid
  | outside =>
    cases h : u.reply with
    | none => exact unchanged valid
    | some status =>
      refine ⟨⟨valid.1, valid.2.1, valid.2.2⟩, .inr ?_⟩
      rw [mode]
      exact .poll (permitted.1 status h)
  | finished | internal | reentered => exact unchanged valid

-- The only way to acquire a live cursor is to validate the entire code
-- against this certificate. No fresh program or installation on resume.
inductive Reach (c : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (env : Environment) (code : Code) : Config → Prop where
  | start : admit c.val.bodies code = true → Reach c env code (initial code c.val.entry)
  | next {s : Config} {u : Choice} : Reach c env code s → Permitted env c.val.bodies s u →
      Reach c env code (step code u s)

theorem run_refines (path : Reach c env code s) :
    admit c.val.bodies code = true ∧ Valid code s ∧ Mandatory.Run c env s.stack s.mode := by
  induction path with
  | start ok =>
    have initialRun : Mandatory.Run c env [c.val.entry] .running := .start
    have checked := (execution_admitted (Mandatory.run_refines initialRun)).2.2
    simp only [Hosted.check, checkRows, Bool.and_eq_true] at checked
    have found := List.contains_iff_mem.mp checked.2.1.1.2
    exact ⟨ok, ⟨entry_ready ok found, by simp [initial], by simp [initial]⟩, initialRun⟩
  | next _ permitted ih =>
    obtain ⟨ok, valid, run⟩ := ih
    obtain ⟨readyNow, matched⟩ := step_refines ok valid permitted
    refine ⟨ok, readyNow, ?_⟩
    rcases matched with ⟨same, idle⟩ | moved
    · rw [← same, ← idle]
      exact run
    · exact .next run moved

-- The mandatory certificate proves that every machine on the current
-- stack is callable. A body containing fact 253 cannot be callable.
-- Check saved continuations too, without assuming which one resumes.
theorem unbound_unreachable (path : Reach c env code s)
    {atFrame : PC} (frame : atFrame ∈ s.pc :: s.saved) (slot : Nat) :
    fetch code atFrame ≠ some (.unbound slot) := by
  intro found
  obtain ⟨ok, _, run⟩ := run_refines path
  obtain ⟨b, member, owner, _, legal⟩ := checked_fetch ok found
  have row : (38,253) ∈ b.rows := of_decide_eq_true ((Bool.and_eq_true _ _).mp legal).1
  have exec := Mandatory.run_refines run
  have graph := Hosted.refines policy_reviewed (execution_admitted exec).2.2
  have absent := (Serial.exclusion graph member row rfl).2
  apply absent
  rw [owner]
  exact (stack_refines policy_reviewed exec).1 _ (List.mem_map_of_mem (f := PC.machine) frame)

theorem run_safe (path : Reach c env code s) :
    capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
      c.val.bodies = bs.map (bind table) ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨_, valid, run⟩ := run_refines path
  obtain ⟨_, captured, bytes, entry, _, linked, _, safe⟩ := Mandatory.run_safe run
  exact ⟨captured, bytes, entry, linked, valid.2.2, safe⟩

-- Self jumps are legal. Progress is a successful instruction fetch with
-- a valid successor, a sponsor pause, an external wait or an explicit
-- termination. This property does not require fairness or termination.
theorem progress (path : Reach c env code s) :
    s.stop = some .returned ∨ s.stop = some .executionError ∨
    s.mode = .finished ∨ s.mode = .outside ∨ s.mode = .paused ∨
    (s.mode = .running ∧ s.stop = none ∧
      ∃ op, fetch code s.pc = some op ∧ op ≠ .opaque ∧
        ∀ u, Permitted env c.val.bodies s u →
          Valid code (step code u s) ∧
          step code u s =
            (if !u.sponsored then { s with mode := .paused }
             else if u.failed then { s with stop := some .executionError }
             else dispatch code u s op)) := by
  obtain ⟨ok, valid, _⟩ := run_refines path
  obtain ⟨_, _, _, _, proper, noBlock, noReentry⟩ := run_safe path
  cases stopped : s.stop with
  | some reason => cases reason <;> simp_all
  | none =>
    cases mode : s.mode with
    | internal => contradiction
    | reentered => contradiction
    | finished | outside | paused => simp
    | running =>
      obtain ⟨op, site⟩ := Option.isSome_iff_exists.mp valid.1
      refine .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, op, site, ?_, ?_⟩))))
      · intro hidden
        subst op
        exact Bool.false_ne_true ((opaque_refused site).symm.trans ok)
      · intro u permitted
        refine ⟨(step_refines ok valid permitted).1, ?_⟩
        simp [step, stopped, mode, site]

theorem pause_resume (code : Code) (s : Config) (pause resume : Choice)
    (running : s.mode = .running) (openFrame : s.stop = none)
    (exhausted : pause.sponsored = false) (granted : resume.sponsored = true) :
    step code resume (step code pause s) = s := by
  cases s
  simp_all [step]

section Controls

-- Finite controls for the cursor checker. The arbitrary bytes below
-- exercise certificate identity only, never executable decoding.
private def source : List Body :=
  [⟨1, [1], [(0,0), (38,2), (38,6), (38,8), (38,5), (38,3)], false⟩,
   ⟨2, [], [(0,0)], false⟩]

private def slots : Bindings :=
  [(2,2,2), (3,3,2), (5,5,0), (6,4,0), (8,8,0)]

private def installed : Installation :=
  ⟨⟨#[1,2]⟩, 1, source.map (bind slots), []⟩

private def demo : Code :=
  [⟨1, 10, [⟨10, [.localOp, .branch 1 11 2 12]⟩, ⟨11, [.call 1, .ret]⟩,
    ⟨12, [.row (38,2), .row (38,4), .row (38,8), .row (38,5)]⟩,
    ⟨13, [.row (38,3)]⟩]⟩, ⟨2, 1, [⟨1, [.retUnit]⟩]⟩]

private def advance : Choice := ⟨true, false, false, false, none, some 2, 0⟩

private def witness : Mandatory.CertifiedPsi ⟨installed.bytes,1⟩ source [(1,2)] [] slots
    (some installed) (fun _ => true) := ⟨installed, rfl⟩

example (env : Environment) : Reach witness env demo (initial demo 1) := .start (by rfl)
example : (Mandatory.certify ⟨installed.bytes,1⟩ source [(1,2)] [] slots
    (some installed) (fun _ => true)).isSome = true := by rfl
example : admit installed.bodies demo = true := by rfl
example : admit [] [] = false := by rfl
example : admit installed.bodies (demo ++ demo) = false := by rfl

private def site (block index : Nat) : Config := ⟨⟨1,block,index⟩, [], .running, none⟩

example : step demo advance (site 10 1) = site 12 0 := by rfl
example : (step demo advance (site 11 0)).stack = [1,1] := by rfl
example : (step demo advance (site 12 0)).stack = [2,1] := by rfl
example : step demo advance (step demo advance (site 12 0)) = site 12 1 := by rfl
example : (step demo advance (site 13 0)).stack = [2] := by rfl
example : (step demo { advance with reply := some .outside } (site 12 1)).mode = .outside := by rfl
example : (step demo advance (site 12 3)).mode = .finished := by rfl

private def single (extra : List Action) : Bool :=
  admit [⟨1, [], [(0,0)], false⟩] [⟨1,1,[⟨1,[.ret]⟩, ⟨2,extra⟩]⟩]

example : single [.jump 1 1] = true := by rfl
example : single [.opaque, .ret] = false := by rfl
example : single [.call 1, .ret] = false := by rfl
example : single [.row (38,5)] = false := by rfl
example : single [.retUnit, .abort] = false := by rfl
example : single [.localOp] = false := by rfl
example : single [.branch 1 1 2 3] = false := by rfl

private def five : Action := .casesOnValue [(1,1), (2,1), (3,1), (4,1), (5,2)]

example : single [five] = true := by rfl
example : single [.casesOnValue []] = false := by rfl
example : single [.casesOnValue [(1,1), (2,1), (3,1), (4,1), (5,3)]] = false := by rfl
example : dispatch [] { advance with caseIndex := 4 } (site 1 0) five = site 2 0 := by rfl
example : (dispatch [] { advance with caseIndex := 5 } (site 1 0) five).stop =
    some .executionError := by rfl
example : (dispatch demo { advance with provider := some 1 } (site 12 0)
    (.bound 2 false)).stack = [2,1] := by rfl
example : (dispatch demo { advance with provider := none } (site 13 0)
    (.bound 2 true)).stack = [2] := by rfl
example : single [.bound 1 true] = false := by rfl

end Controls

#print axioms checked_fetch
#print axioms opaque_refused
#print axioms entry_ready
#print axioms dispatch_refines
#print axioms step_refines
#print axioms run_refines
#print axioms unbound_unreachable
#print axioms run_safe
#print axioms progress
#print axioms pause_resume

end Omega.Synchronization.Compiler.Cursor
