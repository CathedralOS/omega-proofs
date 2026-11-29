import Scheduler

namespace Omega.DriverFlow.Handles
open Omega.DriverFlow

-- A handle includes the generation as well as its slot. The context parameter
-- can include signature identity, universe arity and the complete binder list.
structure Request (Context Handle : Type) where
  context : Context
  term : Handle
  closed : Bool
  localScope : Nat

def Request.key (q : Request C H) : Nat × H :=
  (if q.closed then 0 else q.localScope, q.term)

abbrev Table (H : Type) := Nat × H → Option H
def put [DecidableEq H] (m : Table H) (key : Nat × H) (h : H) : Table H :=
  fun k => if key = k then some h else m k

inductive Operand | result | subject deriving DecidableEq, Repr
def Operand.read (p : Operand) (term value : H) : H :=
  match p with | .result => value | .subject => term

-- The arguments are read from the MIR assignments, independently for the hit,
-- the map write, and the value passed on after that write.
structure Wiring where
  hit : Operand
  store : Operand
  forward : Operand
  deriving DecidableEq, Repr

def identityWiring : Wiring := ⟨.result, .result, .result⟩
def remember : Frame := ⟨"RememberInference", some .inferred, .inferred⟩

def cacheProtocol (r : Rule) : Bool :=
  match r.source with
  | .op "Infer" .inferred =>
    match r.pushed with
    | [] => r.next == .delivered .inferred
    | f :: fs => f == remember && !fs.contains remember
  | .frame f =>
    if f == remember then r.pushed.isEmpty && r.next == .delivered .inferred
    else !r.pushed.contains remember
  | _ => !r.pushed.contains remember

inductive Point (C H : Type)
  | infer (q : Request C H)
  | run (op : String) (kind : Kind)
  | inferred (value : H)
  | checked
  | converted (value : Bool)

def Point.erase : Point C H → DriverFlow.Point
  | .infer _ => .run "Infer" .inferred
  | .run n k => .run n k
  | .inferred _ => .delivered .inferred
  | .checked => .delivered .checked
  | .converted _ => .delivered .converted

inductive Slot (C H : Type)
  | pending (f : Frame)
  | memo (q : Request C H)

def Slot.erase : Slot C H → Frame
  | .pending f => f
  | .memo _ => remember

def push (frames : List Frame) (tail : List (Slot C H)) : List (Slot C H) :=
  frames.reverse.map Slot.pending ++ tail

structure State (C H : Type) where
  point : Point C H
  stack : List (Slot C H)
  table : Table H

structure Write (C H : Type) where
  request : Request C H
  child : H

-- A local operation chooses its next value and children according to its
-- compiled scheduler rule. Its results are otherwise unrestricted here.
inductive Step [DecidableEq H] (p : Wiring) (program : List Rule) :
    State C H → State C H → List (Write C H) → Prop
  | hit (r : Rule) (hr : r ∈ program) (src : r.source = .op "Infer" .inferred)
      (frames : r.pushed = []) (lookup : m q.key = some h) :
    Step p program ⟨.infer q, tail, m⟩ ⟨.inferred (p.hit.read q.term h), tail, m⟩ []
  | miss (r : Rule) (hr : r ∈ program) (src : r.source = .op "Infer" .inferred)
      (frames : r.pushed = remember :: fs) (lookup : m q.key = none) (next : newPoint.erase = r.next) :
    Step p program ⟨.infer q, tail, m⟩ ⟨newPoint, push fs (.memo q :: tail), m⟩ []
  | fresh (r : Rule) (hr : r ∈ program) (src : r.source = .op n k) (other : n ≠ "Infer")
      (next : newPoint.erase = r.next) :
    Step p program ⟨.run n k, tail, m⟩ ⟨newPoint, push r.pushed tail, m⟩ []
  | parent (r : Rule) (hr : r ∈ program) (src : r.source = .frame f) (other : f ≠ remember)
      (ready : oldPoint.erase = .delivered k) (next : newPoint.erase = r.next) :
    Step p program ⟨oldPoint, .pending f :: tail, m⟩ ⟨newPoint, push r.pushed tail, m⟩ []
  | record (r : Rule) (hr : r ∈ program) (src : r.source = .frame remember) :
    Step p program ⟨.inferred h, .memo q :: tail, m⟩
      ⟨.inferred (p.forward.read q.term h), tail, put m q.key (p.store.read q.term h)⟩ [⟨q,h⟩]

inductive Run [DecidableEq H] (p : Wiring) (program : List Rule) :
    State C H → State C H → List (Write C H) → Prop
  | start : Run p program s s []
  | next : Run p program first here hist → Step p program here last added →
    Run p program first last (added ++ hist)

def State.erase (s : State C H) : DriverFlow.Point × List Frame :=
  (s.point.erase,s.stack.map Slot.erase)

private theorem push_erase {fs : List Frame} {tail : List (Slot C H)} :
    (push fs tail).map Slot.erase = fs.reverse ++ tail.map Slot.erase := by
  simp [push, List.map_map, Function.comp_def, Slot.erase]

theorem erase_step [DecidableEq H] {s t : State C H}
    (protocol : ∀ r ∈ program, cacheProtocol r = true)
    (step : Step p program s t written) : DriverFlow.Step program s.erase t.erase := by
  cases step with
  | hit r hr src frames _ =>
    have good := protocol r hr
    simp [cacheProtocol,src,frames] at good
    simpa [State.erase,Point.erase,frames,good] using DriverFlow.Step.dispatch r hr src
  | miss r hr src frames _ next =>
    simpa [State.erase,Point.erase,push_erase,frames,Slot.erase,← next] using DriverFlow.Step.dispatch r hr src
  | fresh r hr src _ next =>
    simpa [State.erase,Point.erase,push_erase,← next] using DriverFlow.Step.dispatch r hr src
  | parent r hr src _ ready next =>
    simpa only [State.erase,List.map_cons,Slot.erase,push_erase,ready,next] using DriverFlow.Step.resume r hr src
  | record r hr src =>
    have good := protocol r hr
    simp [cacheProtocol,src] at good
    simpa [State.erase,Point.erase,Slot.erase,good.1,good.2] using DriverFlow.Step.resume r hr src

theorem erase_run [DecidableEq H] {s t : State C H}
    (protocol : ∀ r ∈ program, cacheProtocol r = true)
    (run : Run p program s t hist) : DriverFlow.Run program s.erase t.erase := by
  induction run with
  | start => exact .start
  | next _ step ih => exact .next ih (erase_step protocol step)

-- Stop at the first delivery to the caller. The caller may already have an
-- arbitrarily deep pending stack; this cut imposes no bound on the child.
inductive Invocation [DecidableEq H] (p : Wiring) (program : List Rule)
    (caller : List (Slot C H)) (q : Request C H) (initial : Table H) :
    State C H → List (Write C H) → Prop
  | start : Invocation p program caller q initial ⟨.infer q,caller,initial⟩ []
  | next : Invocation p program caller q initial here hist →
    (∀ h, here.point = .inferred h → here.stack ≠ caller) →
    Step p program here last added →
    Invocation p program caller q initial last (added ++ hist)

theorem root_invocation [DecidableEq H] {q : Request C H}
    (run : Run p program ⟨.infer q,[],initial⟩ last hist) :
    Invocation p program [] q initial last hist := by
  induction run with
  | start => exact .start
  | next _ step ih =>
    apply Invocation.next ih _ step
    intro h d e
    cases step <;> simp_all

def Outstanding (q : Request C H) (caller : List (Slot C H)) (s : State C H) : Prop :=
  ∃ above, s.stack = above ++ .memo q :: caller

def Receipt (q : Request C H) (caller : List (Slot C H)) (initial : Table H)
    (s : State C H) (hist : List (Write C H)) : Prop :=
  ∃ h, s.point = .inferred h ∧ s.stack = caller ∧ s.table q.key = some h ∧
    ((initial q.key = some h ∧ s.table = initial ∧ hist = []) ∨
     (initial q.key = none ∧ ∃ older, hist = ⟨q,h⟩ :: older))

private theorem prepend_pending {q : Request C H} {xs caller : List (Slot C H)}
    (old : ∃ above, xs = above ++ .memo q :: caller) (fs : List Frame) :
    ∃ above, push fs xs = above ++ .memo q :: caller := by
  obtain ⟨above, rfl⟩ := old
  exact ⟨fs.reverse.map Slot.pending ++ above, by simp [push, List.append_assoc]⟩

private theorem pop_last {top : Slot C H} {tail caller : List (Slot C H)} {q : Request C H}
    (whole : ∃ above, top :: tail = above ++ .memo q :: caller) :
    (top = .memo q ∧ tail = caller) ∨ ∃ above, tail = above ++ .memo q :: caller := by
  obtain ⟨above, h⟩ := whole
  cases above with
  | nil => exact Or.inl (List.cons.inj h)
  | cons x xs => exact Or.inr ⟨xs,(List.cons.inj h).2⟩

private theorem nested_step [DecidableEq H] {q : Request C H} {s t : State C H}
    (miss : initial q.key = none) (busy : Outstanding q caller s)
    (step : Step identityWiring program s t written) :
    Outstanding q caller t ∨ Receipt q caller initial t (written ++ hist) := by
  cases step with
  | hit => exact Or.inl busy
  | miss =>
    obtain ⟨above, eq⟩ := busy
    exact Or.inl (prepend_pending ⟨_ :: above, congrArg (List.cons _) eq⟩ _)
  | fresh => exact Or.inl (prepend_pending busy _)
  | parent =>
    rcases pop_last busy with impossible | rest
    · cases impossible.1
    · exact Or.inl (prepend_pending rest _)
  | record =>
    rcases pop_last busy with ⟨same,empty⟩ | rest
    · cases same
      exact Or.inr ⟨_,rfl,empty,by simp [identityWiring,Operand.read,put], Or.inr ⟨miss,_,rfl⟩⟩
    · exact Or.inl rest

private theorem classify [DecidableEq H] {q : Request C H} {s : State C H}
    (run : Invocation identityWiring program caller q initial s hist) :
    (s = ⟨.infer q,caller,initial⟩ ∧ hist = []) ∨
    (initial q.key = none ∧ Outstanding q caller s) ∨ Receipt q caller initial s hist := by
  induction run with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | next prev first step ih =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨miss,busy⟩ | ⟨h,d,atCaller,_⟩
    · cases step with
      | hit _ _ _ _ hit => exact Or.inr (Or.inr ⟨_,rfl,rfl,hit, Or.inl ⟨hit,rfl,rfl⟩⟩)
      | miss _ _ _ _ absent _ => exact Or.inr (Or.inl ⟨absent,_,rfl⟩)
      | parent _ _ _ _ ready _ => cases ready
    · exact Or.inr ((nested_step miss busy step).imp (And.intro miss) id)
    · exact False.elim ((first h d) atCaller)

theorem first_return [DecidableEq H] {q : Request C H}
    (run : Invocation identityWiring program caller q initial ⟨.inferred h,caller,final⟩ hist) :
    final q.key = some h ∧
    ((initial q.key = some h ∧ final = initial ∧ hist = []) ∨
     (initial q.key = none ∧ ∃ older, hist = ⟨q,h⟩ :: older)) := by
  rcases classify run with ⟨impossible,_⟩ | ⟨_,above,impossible⟩ | ⟨v,same,_,hit,origin⟩
  · cases impossible
  · have lengths := congrArg List.length impossible
    simp at lengths
    exact False.elim ((Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self caller.length)
      (Nat.le_add_left _ above.length))) lengths)
  · cases same
    exact ⟨hit,origin⟩

theorem returned_lookup [DecidableEq H] {q : Request C H} {m final : Table H}
    (run : Run identityWiring program ⟨.infer q,[],m⟩ ⟨.inferred h,[],final⟩ hist) :
    final q.key = some h := (first_return (root_invocation run)).1

def replay [DecidableEq H] (initial : Table H) (key : Nat × H) : List (Write C H) → Option H
  | [] => initial key
  | w :: ws => if w.request.key = key then some w.child else replay initial key ws

theorem cache_history [DecidableEq H] {initial final : State C H}
    (run : Run identityWiring program initial final hist) :
    ∀ k, final.table k = replay initial.table k hist := by
  induction run with
  | start => intro k; rfl
  | next _ step ih =>
    intro k
    cases step with
    | hit | miss | fresh | parent => exact ih k
    | record =>
      simp [replay, put, identityWiring, Operand.read]
      split <;> simp_all

theorem newest_child [DecidableEq H] {q : Request C H} (run : Run identityWiring program
    ⟨.infer q,[],initial⟩ ⟨.inferred h,[],final⟩ hist) :
    replay initial q.key hist = some h := (cache_history run q.key).symm.trans (returned_lookup run)

-- Only authenticated requests from this session may use the interner's
-- identity law. Zero also denotes the original binder prefix for an open term.
structure Reuse (seen : Request C H → Prop) (valid : C → H → H → Prop)
    (ground : H → H → Prop) where
  summary {q s} : seen q → seen s → q.term = s.term → q.closed = s.closed
  openContext {q s} : seen q → seen s → q.closed = false → s.closed = false →
    q.localScope = s.localScope → q.context = s.context
  close {q h} : seen q → q.closed = true → valid q.context q.term h → ground q.term h
  weaken {q h} : seen q → q.closed = true → ground q.term h → valid q.context q.term h

variable {C H : Type} {seen : Request C H → Prop} {valid : C → H → H → Prop} {ground : H → H → Prop}

theorem reuse_returned (laws : Reuse seen valid ground) {q s : Request C H}
    (a : seen q) (b : seen s) (key : q.key = s.key) (typed : valid q.context q.term h) :
    valid s.context s.term h := by
  have termEq : q.term = s.term := congrArg Prod.snd key
  have flag := laws.summary a b termEq
  cases closed : q.closed with
  | false =>
    have other : s.closed = false := flag.symm.trans closed
    have scopes := congrArg Prod.fst key
    simp [Request.key,closed,other] at scopes
    simpa [← laws.openContext a b closed other scopes, ← termEq] using typed
  | true =>
    apply laws.weaken b (flag.symm.trans closed)
    rw [← termEq]
    exact laws.close a closed typed

-- A decoder can also provide the paired source/destination transport directly,
-- when opening the two handle readings is easier than packaging ground evidence.
def Transports (seen : Request C H → Prop) (valid : C → H → H → Prop) : Prop :=
  ∀ {q s : Request C H} {h}, seen q → seen s → q.key = s.key →
    valid q.context q.term h → valid s.context s.term h

theorem replay_valid [DecidableEq H] (transfer : Transports seen valid)
    {q : Request C H} (wanted : seen q) (entry : ∀ h, initial q.key = some h → valid q.context q.term h)
    {hist : List (Write C H)}
    (fresh : ∀ w ∈ hist, seen w.request ∧ valid w.request.context w.request.term w.child)
    (found : replay initial q.key hist = some h) : valid q.context q.term h := by
  induction hist with
  | nil => exact entry h found
  | cons w ws ih =>
    by_cases same : w.request.key = q.key
    · have val : w.child = h := by simpa [replay,same] using found
      obtain ⟨init,typed⟩ := fresh w (by simp)
      exact val ▸ transfer init wanted same typed
    · exact ih (fun u hu => fresh u (List.mem_cons_of_mem w hu)) (by simpa [replay,same] using found)

theorem returned_valid [DecidableEq H] (laws : Reuse seen valid ground)
    {q : Request C H} (wanted : seen q)
    (run : Run identityWiring program ⟨.infer q,[],initial⟩ ⟨.inferred h,[],final⟩ hist)
    (entry : ∀ v, initial q.key = some v → valid q.context q.term v)
    (fresh : ∀ w ∈ hist, seen w.request ∧ valid w.request.context w.request.term w.child) :
    valid q.context q.term h := replay_valid (reuse_returned laws) wanted entry fresh (newest_child run)

end Omega.DriverFlow.Handles
