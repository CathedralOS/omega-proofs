import PsiCompatibility

namespace Omega.Synchronization.Compiler.Serial

open Compatibility

-- Each tag comes from the ordinary projection. The second byte identifies
-- the origin or the installed dispatch, before any guest code runs.
abbrev Row := Nat × Nat

inductive Effect where
  | localStep | declaration | provider | descriptor | exit | timer | unknown
  deriving DecidableEq, Repr

def decode : Row → Effect
  | (0, 0) => .localStep
  | (121, 1) => .declaration
  | (111, 10) | (127, 14) | (38, 13) => .localStep
  | (71, 9) | (72, 9) | (73, 9) | (74, 9) | (75, 9) => .localStep
  | (38, 2) | (38, 3) => .provider
  | (38, 4) => .descriptor
  | (38, 5) => .exit
  | (38, 6) | (38, 11) | (38, 12) => .localStep
  | (38, 8) => .timer
  | _ => .unknown

def accepts (published : List Nat) (rows : List Row) : Bool :=
  !published.isEmpty && decide (rows.map Prod.fst = published) &&
    rows.all fun r => decide (decode r ≠ .unknown)

theorem exact_rows {xs : List Nat} {rs : List Row} :
    accepts xs rs = true ↔ xs ≠ [] ∧ rs.map Prod.fst = xs ∧
      ∀ r ∈ rs, decode r ≠ .unknown := by
  simp [accepts, and_assoc]

theorem no_escape {xs : List Nat} {rs : List Row} {r : Row}
    (mem : r ∈ rs) (bad : decode r = .unknown) : accepts xs rs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact (exact_rows.mp ok).2.2 r mem bad

theorem automatic {xs : List Nat} {summary : Summary} (ok : check summary xs = true) :
    accepts xs (xs.map (fun x => (x, 0))) = true := by
  obtain ⟨_, ne, zero⟩ := absence_iff.mp ok
  refine exact_rows.mpr ⟨ne, by simp [Function.comp_def], ?_⟩
  intro r mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  simp [zero x hx, decode]

-- Overapproximate control flow by allowing every row at every instruction
-- boundary. Local provider bodies are part of the same projection. Metadata
-- rows have no runtime action. A sponsor can pause at any point.
inductive State where
  | running | paused | outside | finished | internal | reentered
  deriving DecidableEq

-- An external wait need never complete. The provider cannot call back into
-- guest code or acquire a dependency on an internal worker.
structure Environment where
  descriptor : State → Prop
  contract : ∀ s, descriptor s → s = .running ∨ s = .outside ∨ s = .finished

def targets (env : Environment) (effect : Effect) (s : State) : Prop :=
  match effect with
  | .localStep | .provider => s = .running ∨ s = .finished
  | .descriptor => env.descriptor s
  | .timer => s = .running ∨ s = .outside ∨ s = .finished
  | .exit => s = .finished
  | .declaration => False
  | .unknown => True

-- The only atomic endpoints in the serial profile are local scalar
-- slots. A missing slot, a resident backing, or validation failure
-- terminates the invocation before the access. The scalar computation
-- is abstract. Its result cannot install a continuation or wait.
inductive Access where
  | load | store | swap | compare | once | modify
  deriving DecidableEq

def Access.tag : Access → Nat
  | .load => 71
  | .store => 72
  | .swap => 73
  | .compare | .once => 74
  | .modify => 75

inductive Slot where
  | missing | resident | scalar (old : Nat)

structure Transfer where
  read : Option Nat
  write : Option Nat

def transfer (a : Access) (old expected value : Nat) (modify : Nat → Nat) : Transfer :=
  match a with
  | .load => ⟨some old, none⟩
  | .store => ⟨none, some value⟩
  | .swap => ⟨some old, some value⟩
  | .compare | .once => ⟨some old, if old = expected then some value else none⟩
  | .modify => ⟨some old, some (modify old)⟩

def dispatch (slot : Slot) (valid : Bool) (a : Access) (expected value : Nat)
    (modify : Nat → Nat) : Option Transfer :=
  match slot, valid with
  | .scalar old, true => some (transfer a old expected value modify)
  | _, _ => none

theorem access_exact (slot : Slot) (valid : Bool) (a : Access) (expected value : Nat)
    (modify : Nat → Nat) (result : Transfer) :
    dispatch slot valid a expected value modify = some result ↔
      valid = true ∧ ∃ old, slot = .scalar old ∧
        transfer a old expected value modify = result := by
  cases slot <;> cases valid <;> simp [dispatch]

def accessState : Option Transfer → State
  | some _ => .running
  | none => .finished

theorem access_refines (env : Environment) (slot : Slot) (valid : Bool) (a : Access)
    (expected value : Nat) (modify : Nat → Nat) :
    let s := accessState (dispatch slot valid a expected value modify)
    targets env (decode (a.tag, 9)) s ∧ s ≠ .internal ∧ s ≠ .outside ∧ s ≠ .reentered := by
  cases dispatch slot valid a expected value modify <;>
    cases a <;> simp [accessState, decode, targets, Access.tag]

#print axioms access_exact
#print axioms access_refines

-- The installed local adapters and checked access operations can finish
-- or continue locally. I/O instead requires the external descriptor premise.
inductive LocalReply where
  | completed | trapped | rejected

def localState : LocalReply → State
  | .completed => .running
  | .trapped | .rejected => .finished

theorem installed_local (env : Environment) (reply : LocalReply) :
    let s := localState reply
    targets env (decode (38, 11)) s ∧ targets env (decode (38, 12)) s ∧
    s ≠ .internal ∧ s ≠ .outside ∧ s ≠ .reentered := by
  cases reply <;> simp [localState, decode, targets]

#print axioms installed_local

-- A closed provider forwards both values without an intervening write.
-- All incoming calls must establish mismatch, even in dormant bodies.
def waitState (word expected : Nat) : State :=
  if word = expected then .internal else .running

theorem immediate (env : Environment) {calls : List (Nat × Nat)}
    (checked : calls.all (fun pair => pair.1 != pair.2) = true)
    {word expected : Nat} (site : (word, expected) ∈ calls) :
    targets env (decode (38, 11)) (waitState word expected) ∧
    waitState word expected ≠ .internal := by
  have diff : word ≠ expected := by simpa using List.all_eq_true.mp checked _ site
  simp [waitState, diff, targets, decode]

-- A park returns the unique runnable token to the stepping caller.
-- Holding a suspended frame or a lease never waits for another worker.
structure ActivationState where
  callerRuns : Bool
  childRuns : Bool
  parked : Bool
  leased : Bool

def ActivationState.valid (s : ActivationState) : Prop :=
  s.callerRuns ≠ s.childRuns ∧ (s.parked → s.callerRuns) ∧ (s.leased → s.parked)

inductive OwnerTransfer : ActivationState → ActivationState → Prop where
  | step : OwnerTransfer ⟨true,false,false,false⟩ ⟨false,true,false,false⟩
  | park : OwnerTransfer ⟨false,true,false,false⟩ ⟨true,false,true,false⟩
  | lease : OwnerTransfer ⟨true,false,true,false⟩ ⟨true,false,true,true⟩
  | resume (leased : Bool) : OwnerTransfer ⟨true,false,true,leased⟩ ⟨true,false,false,false⟩
  | finish : OwnerTransfer ⟨false,true,false,false⟩ ⟨true,false,false,false⟩

def transferState (s : ActivationState) : State :=
  if s.callerRuns || s.childRuns then .running else .internal

theorem handoff (env : Environment) {before after : ActivationState}
    (transitionProof : OwnerTransfer before after) :
    after.valid ∧
    targets env (decode (38, 13)) (transferState after) ∧
    targets env (decode (127, 14)) (transferState after) ∧
    transferState after ≠ .internal := by
  cases transitionProof <;> simp [ActivationState.valid, transferState, targets, decode]

#print axioms immediate
#print axioms handoff

-- A closed numeric adapter can return a scalar or a classification
-- aggregate, trap, or reject an invalid request. There is no pending
-- operation, continuation into the guest or descriptor wait.
inductive NumericReply where
  | scalar | aggregate | trap | rejected

def numericState : NumericReply → State
  | .scalar | .aggregate => .running
  | .trap | .rejected => .finished

theorem numeric_refines (env : Environment) (reply : NumericReply) :
    targets env (decode (38, 6)) (numericState reply) ∧
    numericState reply ≠ .outside ∧ numericState reply ≠ .internal ∧
    numericState reply ≠ .reentered := by
  cases reply <;> simp [numericState, targets, decode]

#print axioms numeric_refines

-- A timer poll is either refused or descriptor-free and finite. The
-- arithmetic guard corresponds to checked conversion and multiplication.
def duration (count : Nat) (ms : Int) : Option Nat :=
  if count ≠ 0 ∨ ms < 0 ∨ ms.toNat > UInt64.size - 1 then none
  else if ms.toNat * 1000000 ≥ UInt64.size then none
  else some (ms.toNat * 1000000)

theorem duration_exact (count : Nat) (ms : Int) (ns : Nat) :
    duration count ms = some ns ↔
      count = 0 ∧ 0 ≤ ms ∧ ns = ms.toNat * 1000000 ∧ ns < UInt64.size := by
  unfold duration
  split
  · simp [UInt64.size] at *; omega
  · split <;> simp [UInt64.size] at * <;> omega

inductive Clock where
  | virtualTime
  | live
  | limited (remaining : Nat)

-- Failure includes a busy clock, poison, malformed operands, a rejected
-- status result or an unrepresentable virtual time. A live delay can
-- finish or remain external. It cannot park on a descriptor.
def timerState (count : Nat) (ms : Int) (ready : Bool) (clock : Clock) (done : Bool) : State :=
  if !ready then .finished else
  match duration count ms with
  | none => .finished
  | some ns =>
    let sleep := if done then State.running else State.outside
    match clock with
    | .virtualTime => .running
    | .live => sleep
    | .limited budget => if ns ≤ budget then sleep else .finished

theorem timer_refines (env : Environment) (count : Nat) (ms : Int)
    (ready : Bool) (clock : Clock) (done : Bool) :
    let s := timerState count ms ready clock done
    targets env (decode (38, 8)) s ∧ s ≠ .internal ∧ s ≠ .reentered ∧
      (s = .outside → ∃ ns, duration count ms = some ns ∧ clock ≠ .virtualTime ∧
        ∀ limit, clock = .limited limit → ns ≤ limit) := by
  cases clock <;> cases ready <;> cases done <;>
    cases h : duration count ms <;> simp [timerState, h, targets, decode] <;>
    split <;> simp_all

#print axioms duration_exact
#print axioms timer_refines

inductive Step (env : Environment) (rs : List Row) : State → State → Prop where
  | execute {r s} : r ∈ rs → targets env (decode r) s → Step env rs .running s
  | pause : Step env rs .running .paused
  | resume : Step env rs .paused .running
  | poll {s} : env.descriptor s → Step env rs .outside s

inductive Reachable (env : Environment) (rs : List Row) : State → Prop where
  | start : Reachable env rs .running
  | next {s t} : Reachable env rs s → Step env rs s t → Reachable env rs t

theorem serial_safe {xs : List Nat} {rs : List Row} (ok : accepts xs rs = true)
    (env : Environment) {s} (path : Reachable env rs s) :
    s ≠ .internal ∧ s ≠ .reentered := by
  cases path with
  | start => simp
  | next _ step =>
    cases step with
    | pause | resume => simp
    | poll reply => rcases env.contract _ reply with rfl | rfl | rfl <;> simp
    | @execute r _ mem result =>
      have known := (exact_rows.mp ok).2.2 r mem
      cases h : decode r <;> simp [h, targets] at known result
      all_goals first
        | exact False.elim known
        | rcases env.contract _ result with rfl | rfl | rfl <;> simp
        | rcases result with rfl | rfl | rfl <;> simp
        | rcases result with rfl | rfl <;> simp
        | subst s; simp

-- No supplied origin facts are needed when the entire ordered map is
-- neutral. Both producers can use this same decision and execution model.
def neutralRows (xs : List Nat) : List Row := xs.map (fun x => (x, 0))

theorem neutral_safe {xs : List Nat} {reported : Summary} (ok : check reported xs = true)
    (env : Environment) {s} (path : Reachable env (neutralRows xs) s) :
    s ≠ .internal ∧ s ≠ .reentered :=
  serial_safe (automatic ok) env path

-- A publication retains dormant helpers. Absence of a provider is only
-- permitted in a body outside a closed set containing the actual entry.
structure Body where
  id : Nat
  calls : List Nat
  rows : List Row
  candidate : Bool
  deriving DecidableEq

inductive Called (entry : Nat) (bs : List Body) : Nat → Prop where
  | start : Called entry bs entry
  | call {b target} : Called entry bs b.id → b ∈ bs → target ∈ b.calls →
      Called entry bs target

  | indirect {b target} : Called entry bs b.id → b ∈ bs → (111,10) ∈ b.rows →
      target ∈ bs → target.candidate = true → Called entry bs target.id

-- Marked targets come from the complete descriptor table of the
-- installed module, independently of the selected operand or contract.
def computed (b : Body) : Bool :=
  b.rows.any fun r => decide (r = (111,10))

def catalogClosed (bs : List Body) (live : Nat → Bool) : Bool :=
  (bs.all fun b => !computed b) ||
    (bs.any Body.candidate && ((bs.all fun b => !live b.id || !computed b) ||
      bs.all fun b => !b.candidate || live b.id))

def selected (bs : List Body) (live : Nat → Bool) : List Row :=
  (bs.filter (fun b => live b.id)).flatMap Body.rows

def validate (published : List Nat) (entry : Nat) (bs : List Body) (live : Nat → Bool) : Bool :=
  let ids := bs.map Body.id
  let active := selected bs live
  catalogClosed bs live && decide ((bs.flatMap Body.rows).map Prod.fst = published) &&
    live entry && ids.contains entry &&
    bs.all (fun b => b.calls.all fun target =>
      ids.contains target && (!live b.id || live target)) &&
    bs.all (fun b => b.rows.all fun r =>
      decide (decode r ≠ .unknown) || (!live b.id && decide (r = (38, 253)))) &&
    bs.all (fun b => (b.rows.countP fun r => decode r == .provider) ≤ b.calls.length) &&
    accepts (active.map Prod.fst) active

variable {published : List Nat} {entry : Nat} {bs : List Body} {live : Nat → Bool}

theorem included (ok : validate published entry bs live = true)
    {id} (path : Called entry bs id) : live id = true := by
  simp only [validate, Bool.and_eq_true, List.all_eq_true] at ok
  induction path with
  | start => exact ok.1.1.1.1.1.2
  | @indirect b t _ mem row target marked ih =>
    have has : computed b = true := List.any_eq_true.mpr ⟨_, row, rfl⟩
    have closed := ok.1.1.1.1.1.1.1
    unfold catalogClosed at closed
    rcases (Bool.or_eq_true _ _).mp closed with none | someCall
    · have h := List.all_eq_true.mp none b mem
      rw [has] at h
      exact False.elim (Bool.false_ne_true h)
    rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp someCall).2 with dormant | all
    · have h := List.all_eq_true.mp dormant b mem
      rw [ih, has] at h
      exact False.elim (Bool.false_ne_true h)
    · have h := List.all_eq_true.mp all t target
      rw [marked] at h
      exact h
  | @call b target _ mem edge ih =>
    have closed := (ok.1.1.1.2 b mem target edge).2
    rw [ih] at closed
    exact closed

theorem exclusion (ok : validate published entry bs live = true)
    {b : Body} (mem : b ∈ bs) {r} (occurs : r ∈ b.rows) (unknown : decode r = .unknown) :
    r = (38, 253) ∧ ¬ Called entry bs b.id := by
  have facts := ok
  simp only [validate, Bool.and_eq_true, List.all_eq_true] at facts
  have why := facts.1.1.2 b mem r occurs
  simp [unknown] at why
  exact ⟨why.2, fun path => Bool.false_ne_true (why.1.symm.trans (included ok path))⟩

theorem graph_safe (ok : validate published entry bs live = true)
    (env : Environment) {s} (path : Reachable env (selected bs live) s) :
    (bs.flatMap Body.rows).map Prod.fst = published ∧ s ≠ .internal ∧ s ≠ .reentered := by
  simp only [validate, Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1.1.1.1.1.1.2, serial_safe ok.2 env path⟩

#print axioms neutral_safe
#print axioms included
#print axioms exclusion
#print axioms graph_safe

#print axioms exact_rows
#print axioms no_escape
#print axioms automatic
#print axioms serial_safe

end Omega.Synchronization.Compiler.Serial
