import PsiAtomicPolicy

namespace Omega.Synchronization.Compiler.DirectTransfer

-- Project only the fields used by direct_caller_transfers. A plan's
-- frontier commitment, loan and storage evidence need separate validation.
-- The caller-owned activation protocol is a different admission rule.
inductive Target where
  | machine (id : Nat)
  | boundary (id : Nat)
  deriving DecidableEq

structure Link where
  operation : Nat
  crossing : Nat
  target : Target
  deriving DecidableEq

def Link.key (l : Link) := (l.operation, l.crossing)

inductive Kind where
  | immediate
  | atomic (a : Serial.Access) (order failure : AtomicPolicy.Order)
  | call (callee : Nat)
  | unsupported (tag : Nat)

structure Op where
  id : Nat
  kind : Kind
  crossing : Option Nat

structure Body where
  id : Nat
  maySuspend : Bool
  ops : List Op
  mustBlock : Bool := false
  mustSuspend : Bool := false
  externalCompletion : Bool := false
  -- Include every InvokeNoNormal and cleanup invocation separately.
  otherCalls : List Nat := []
  unsupportedExit : Bool := false

structure Program where
  bodies : List Body
  count : Nat
  plans : List Link
  sites : List Link
  activations : Nat := 0
  descriptors : Nat := 0
  candidates : Nat := 0
  callbacks : Nat := 0
  interrupts : Nat := 0

def lookup (p : Program) (id : Nat) := p.bodies.find? (·.id == id)

def crossingLink (op : Op) : Option Link :=
  match op.kind, op.crossing with
  | .call callee, some c => some ⟨op.id, c, .machine callee⟩
  | _, _ => none

-- Enumerate all operation occurrences, including dormant machines.
def occurrences (p : Program) : List Link :=
  p.bodies.flatMap fun b => b.ops.filterMap crossingLink

-- Sites and plans are positionally paired. Their order need not be
-- visitation order. Require a bijection by the full key and target
-- independently of the producer's binary search and coverage bitset.
def cover (p : Program) : Bool :=
  decide (p.count ≠ 0 ∧ p.count = p.plans.length ∧ p.sites = p.plans ∧
    (p.plans.map Link.key).Nodup ∧ ((occurrences p).map Link.key).Nodup) &&
  (occurrences p).all (fun row => decide (row ∈ p.plans)) &&
  p.plans.all (fun row => decide (row ∈ occurrences p))

def closed (p : Program) : Bool :=
  decide (p.activations = 0 ∧ p.descriptors = 0 ∧ p.candidates = 0 ∧
    p.callbacks = 0 ∧ p.interrupts = 0 ∧ (p.bodies.map Body.id).Nodup)

def checkOp (p : Program) (b : Body) (op : Op) : Bool :=
  match op.kind with
  | .immediate => op.crossing.isNone
  | .atomic a o f => op.crossing.isNone && AtomicPolicy.legal a o f
  | .call id =>
    match lookup p id with
    | none => false
    | some target =>
      match op.crossing with
      | none => !target.maySuspend
      | some _ => b.maySuspend && target.maySuspend
  | .unsupported _ => false

-- Stronger than inspecting the op vector alone. The extraction boundary
-- must account for non-operation control effects and classify unknown exits
-- conservatively. A may-block declaration alone is not a mandatory wait.
def checkBody (p : Program) (b : Body) : Bool :=
  decide (b.mustBlock = false ∧ b.mustSuspend = false ∧
    b.externalCompletion = false ∧ b.unsupportedExit = false) &&
  b.otherCalls.all (fun id => (lookup p id).isSome) && b.ops.all (checkOp p b)

def admit (p : Program) := closed p && cover p && p.bodies.all (checkBody p)

variable {p : Program} {b : Body} {op : Op} {row : Link}

theorem closed_graph (ok : admit p = true) :
    p.activations = 0 ∧ p.descriptors = 0 ∧ p.candidates = 0 ∧
    p.callbacks = 0 ∧ p.interrupts = 0 ∧ (p.bodies.map Body.id).Nodup :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1

theorem coverage (ok : admit p = true) :
    p.count ≠ 0 ∧ p.count = p.plans.length ∧ p.sites = p.plans ∧
    (p.plans.map Link.key).Nodup ∧ ((occurrences p).map Link.key).Nodup ∧
    ∀ r, r ∈ occurrences p ↔ r ∈ p.plans := by
  have checked := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).2
  simp only [cover, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨⟨⟨ne, count, same, plans, ops⟩, forward⟩, back⟩ := checked
  exact ⟨ne, count, same, plans, ops, fun r => ⟨forward r, back r⟩⟩

-- Even a second target for the same key would violate this property.
def UniqueAt (xs : List Link) (r : Link) : Prop :=
  ∃ i : Nat, xs[i]? = some r ∧
    ∀ (j : Nat) s, xs[j]? = some s → s.key = r.key → j = i ∧ s = r

private theorem unique {xs : List Link} (keys : (xs.map Link.key).Nodup)
    (mem : row ∈ xs) : UniqueAt xs row := by
  obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨i, slot, ?_⟩
  intro j s got same
  have distinct := List.pairwise_iff_getElem.mp (List.pairwise_map.mp keys)
  obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.mp slot
  obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.mp got
  have matchKey : xs[j].key = xs[i].key := by rw [ej, ei, same]
  rcases Nat.lt_trichotomy j i with lt | eq | gt
  · exact False.elim (distinct j i hj hi lt matchKey)
  · subst j
    exact ⟨rfl, ej.symm.trans ei⟩
  · exact False.elim (distinct i j hi hj gt matchKey.symm)

theorem bijection (ok : admit p = true)
    (mem : row ∈ occurrences p ∨ row ∈ p.plans ∨ row ∈ p.sites) :
    UniqueAt (occurrences p) row ∧ UniqueAt p.plans row ∧ p.sites = p.plans := by
  obtain ⟨_, _, same, keys, ops, both⟩ := coverage ok
  rw [same, both] at mem
  have present : row ∈ p.plans := by simpa using mem
  exact ⟨unique ops ((both row).mpr present), unique keys present, same⟩

theorem body_policy (ok : admit p = true) (member : b ∈ p.bodies) :
    (b.mustBlock = false ∧ b.mustSuspend = false ∧ b.externalCompletion = false ∧
      b.unsupportedExit = false) ∧
    (∀ id ∈ b.otherCalls, (lookup p id).isSome = true) ∧
    ∀ o ∈ b.ops, checkOp p b o = true := by
  have checked := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 b member
  simpa [checkBody, and_assoc] using checked

theorem matched_call (ok : admit p = true) (member : b ∈ p.bodies)
    (site : op ∈ b.ops) {crossing : Nat} (marked : op.crossing = some crossing) :
    ∃ id target, op.kind = .call id ∧ lookup p id = some target ∧
      b.maySuspend = true ∧ target.maySuspend = true ∧
      UniqueAt p.plans ⟨op.id, crossing, .machine id⟩ ∧ p.sites = p.plans := by
  have checked := (body_policy ok member).2.2 op site
  cases kind : op.kind with
  | immediate | atomic | unsupported => simp [checkOp, kind, marked] at checked
  | call id =>
    cases dest : lookup p id with
    | none => simp [checkOp, kind, dest] at checked
    | some target =>
      simp only [checkOp, kind, dest, marked, Bool.and_eq_true] at checked
      have occurrence : Link.mk op.id crossing (.machine id) ∈ occurrences p :=
        List.mem_flatMap.mpr ⟨b, member, List.mem_filterMap.mpr
          ⟨op, site, by simp [crossingLink, kind, marked]⟩⟩
      exact ⟨id, target, rfl, dest, checked.1, checked.2, (bijection ok (.inl occurrence)).2⟩

theorem plan_used (ok : admit p = true) (mem : row ∈ p.plans) :
    ∃ body ∈ p.bodies, ∃ o ∈ body.ops, ∃ id,
      o.kind = .call id ∧ o.id = row.operation ∧
      o.crossing = some row.crossing ∧ row.target = .machine id := by
  have seen := ((coverage ok).2.2.2.2.2 row).mpr mem
  obtain ⟨body, member, items⟩ := List.mem_flatMap.mp seen
  obtain ⟨o, site, hit⟩ := List.mem_filterMap.mp items
  refine ⟨body, member, o, site, ?_⟩
  unfold crossingLink at hit
  split at hit
  next callee crossing kind marked =>
    cases hit
    exact ⟨callee, kind, rfl, marked, rfl⟩
  next => contradiction

theorem unmarked_call (ok : admit p = true) (member : b ∈ p.bodies)
    (site : op ∈ b.ops) {id : Nat} (call : op.kind = .call id) (plain : op.crossing = none) :
    ∃ target, lookup p id = some target ∧ target.maySuspend = false := by
  have checked := (body_policy ok member).2.2 op site
  cases dest : lookup p id with
  | none => simp [checkOp, call, dest] at checked
  | some target => exact ⟨target, rfl, by simpa [checkOp, call, dest, plain] using checked⟩

-- A wait/notify operation, a fence, an indirect call or a boundary
-- instruction has no constructor in Serial.Access. The shared legal-order
-- checker and scalar-slot semantics apply to every accepted atomic.
theorem nonwaiting_atomic (ok : admit p = true) (member : b ∈ p.bodies)
    (site : op ∈ b.ops) {a o f} (atomic : op.kind = .atomic a o f)
    (env : Serial.Environment) (slot : Serial.Slot) (valid : Bool)
    (expected value : Nat) (modify : Nat → Nat) :
    let s := Serial.accessState (Serial.dispatch slot valid a expected value modify)
    op.crossing = none ∧ AtomicPolicy.legal a o f = true ∧
    s ≠ .internal ∧ s ≠ .outside ∧ s ≠ .reentered := by
  have checked := (body_policy ok member).2.2 op site
  simp [checkOp, atomic] at checked
  exact ⟨checked.1, checked.2, (Serial.access_refines env slot valid a expected value modify).2⟩

-- A nonempty stack represents one active caller and its suspended callers.
-- A return pops one frame. A trap can terminate the whole invocation.
-- Arbitrary recursive calls and arbitrary instruction order in each body
-- are allowed. We make no termination or fairness claim.
inductive State where
  | stack (frames : List Body)
  | waiting

def enter (p : Program) (id : Nat) (frames : List Body) : State :=
  match lookup p id with
  | some callee => .stack (callee :: frames)
  | none => .waiting

-- The projected transition for a crossing consumes the synchronous
-- call site. An unmatched site could instead transfer to a scheduler.
def dispatch (p : Program) (op : Op) (frames : List Body) : State :=
  match op.kind with
  | .immediate | .atomic .. => if op.crossing.isNone then .stack frames else .waiting
  | .unsupported _ => .waiting
  | .call id =>
    match op.crossing with
    | none => enter p id frames
    | some c =>
      if Link.mk op.id c (.machine id) ∈ p.sites then enter p id frames else .waiting

theorem synchronous (ok : admit p = true) (member : b ∈ p.bodies) (site : op ∈ b.ops)
    {id : Nat} (call : op.kind = .call id) (frames : List Body) :
    ∃ callee ∈ p.bodies, callee.id = id ∧ dispatch p op frames = .stack (callee :: frames) := by
  have direct : dispatch p op frames = enter p id frames := by
    cases crossing : op.crossing with
    | none => simp [dispatch, call, crossing]
    | some c =>
      obtain ⟨t, _, kind, _, _, _, ⟨i, got, _⟩, paired⟩ := matched_call ok member site crossing
      have equal : t = id := Kind.call.inj (kind.symm.trans call)
      subst t
      have hit := List.mem_of_getElem? got
      simp [dispatch, call, crossing, paired, hit]
  have checked := (body_policy ok member).2.2 op site
  cases dest : lookup p id with
  | none => simp [checkOp, call, dest] at checked
  | some callee =>
    have owner := List.find?_some dest
    exact ⟨callee, List.mem_of_find?_eq_some dest, by simpa using owner,
      by simp [direct, enter, dest]⟩

theorem immediate_or_call (ok : admit p = true) (member : b ∈ p.bodies)
    (site : op ∈ b.ops) (frames : List Body) :
    dispatch p op frames = .stack frames ∨
    ∃ callee ∈ p.bodies, op.kind = .call callee.id ∧
      dispatch p op frames = .stack (callee :: frames) := by
  have checked := (body_policy ok member).2.2 op site
  cases kind : op.kind with
  | unsupported => simp [checkOp, kind] at checked
  | immediate | atomic =>
    simp [checkOp, kind] at checked
    left
    simp_all [dispatch]
  | call id =>
    obtain ⟨callee, inside, owner, moved⟩ := synchronous ok member site kind frames
    exact .inr ⟨callee, inside, congrArg Kind.call owner.symm, moved⟩

inductive Reach (p : Program) : State → Prop where
  | start {root} : root ∈ p.bodies → Reach p (.stack [root])
  | instruction {head rest o} : Reach p (.stack (head :: rest)) → o ∈ head.ops →
      Reach p (dispatch p o (head :: rest))
  | auxiliary {head rest id} : Reach p (.stack (head :: rest)) → id ∈ head.otherCalls →
      Reach p (enter p id (head :: rest))
  | wait {head rest} : Reach p (.stack (head :: rest)) →
      (head.mustBlock ∨ head.mustSuspend ∨ head.externalCompletion ∨ head.unsupportedExit) →
      Reach p .waiting
  | leave {head rest} : Reach p (.stack (head :: rest)) → Reach p (.stack rest)
  | trap {head rest} : Reach p (.stack (head :: rest)) → Reach p (.stack [])

def Safe (p : Program) : State → Prop
  | .stack frames => ∀ frame ∈ frames, frame ∈ p.bodies
  | .waiting => False

theorem invariant (ok : admit p = true) {s : State} (path : Reach p s) : Safe p s := by
  induction path with
  | start root => simpa [Safe] using root
  | instruction _ site ih =>
    rcases immediate_or_call ok (ih _ (.head _)) site _ with same | ⟨callee, mem, _, moved⟩
    · rw [same]
      exact ih
    · rw [moved]
      exact List.forall_mem_cons.mpr ⟨mem, ih⟩
  | @auxiliary head rest id _ aux ih =>
    have valid := (body_policy ok (ih head (.head _))).2.1 id aux
    obtain ⟨callee, dest⟩ := Option.isSome_iff_exists.mp valid
    rw [enter, dest]
    exact List.forall_mem_cons.mpr ⟨List.mem_of_find?_eq_some dest, ih⟩
  | wait _ waiting ih =>
    obtain ⟨⟨noBlock, noSuspend, localExit, known⟩, _⟩ := body_policy ok (ih _ (.head _))
    simp [noBlock, noSuspend, localExit, known] at waiting
  | leave _ ih => exact fun frame member => ih frame (.tail _ member)
  | trap => simp [Safe]

theorem no_wait (ok : admit p = true) : ¬ Reach p .waiting :=
  fun path => invariant ok path

-- The hosted row (127,14) also represents a separate caller-owned
-- protocol. Here the evidence is a direct call into a local stack frame.
def status : State → Serial.State
  | .stack [] => .finished
  | .stack (_ :: _) => .running
  | .waiting => .internal

theorem serial_transfer (ok : admit p = true) (member : b ∈ p.bodies)
    (site : op ∈ b.ops) {crossing : Nat} (marked : op.crossing = some crossing)
    (frames : List Body) (env : Serial.Environment) :
    let after := status (dispatch p op frames)
    Serial.targets env (Serial.decode (127, 14)) after ∧ after = .running := by
  obtain ⟨_, _, kind, _⟩ := matched_call ok member site marked
  obtain ⟨_, _, _, moved⟩ := synchronous ok member site kind frames
  simp [moved, status, Serial.targets, Serial.decode]

-- A recursive call cycle with no wait is legal. Visitation order is the
-- reverse of plan order. Every proposed mutation below must fail closed.
private def first : Link := ⟨1, 8, .machine 4⟩
private def second : Link := ⟨2, 9, .machine 3⟩
private def one : Body := {
  id := 3, maySuspend := true, ops := [⟨1, .call 4, some 8⟩] }
private def two : Body := {
  id := 4, maySuspend := true, ops := [⟨2, .call 3, some 9⟩,
    ⟨3, .atomic .load .receive .relaxed, none⟩, ⟨4, .call 5, none⟩] }
private def leaf : Body := { id := 5, maySuspend := false, ops := [⟨5, .immediate, none⟩] }
private def sample : Program := {
  bodies := [two, one, leaf], count := 2, plans := [first, second], sites := [first, second] }
private def withLeaf (extra : Body) := { sample with bodies := [two, one, extra] }
private def extraOp (op : Op) := withLeaf { leaf with ops := [op] }

example : admit sample = true := by decide
example : admit { sample with count := 1 } = false := by decide
example : admit { sample with plans := [], sites := [], count := 0 } = false := by decide
example : admit { sample with plans := [first], sites := [first], count := 1 } = false := by decide
example : admit { sample with sites := [second, first] } = false := by decide
example : admit { sample with sites := [first, first] } = false := by decide
private def paired (rows : List Link) :=
  { sample with count := rows.length, plans := rows, sites := rows }

example : admit (paired [first, second, first]) = false := by decide
example : admit (paired [first, second, ⟨3, 1, .machine 5⟩]) = false := by decide
example : admit (paired [first, ⟨2, 9, .machine 5⟩]) = false := by decide
example : admit (paired [first, ⟨2, 9, .boundary 3⟩]) = false := by decide
example : admit (paired [first, ⟨2, 8, .machine 3⟩]) = false := by decide
example : admit (paired [first, ⟨1, 9, .machine 3⟩]) = false := by decide
example : admit { sample with bodies := [two, two, one, leaf] } = false := by decide
example : admit { sample with bodies := [two, {one with ops := one.ops ++ one.ops}, leaf] } =
    false := by decide
example : admit (withLeaf { leaf with mustSuspend := true }) = false := by decide
example : admit (withLeaf { leaf with mustBlock := true }) = false := by decide
example : admit (withLeaf { leaf with externalCompletion := true }) = false := by decide
example : admit (withLeaf { leaf with maySuspend := true }) = false := by decide
example : admit (withLeaf { leaf with otherCalls := [7] }) = false := by decide
example : admit (extraOp ⟨5, .immediate, some 8⟩) = false := by decide
example : admit (extraOp ⟨5, .atomic .load .publish .relaxed, none⟩) = false := by decide
example : admit (extraOp ⟨5, .unsupported 76, none⟩) = false := by decide
example : admit { sample with activations := 1 } = false := by decide
example : admit { sample with descriptors := 1 } = false := by decide
example : admit { sample with callbacks := 1 } = false := by decide
example : admit { sample with candidates := 1 } = false := by decide
example : admit { sample with interrupts := 1 } = false := by decide

#print axioms closed_graph
#print axioms coverage
#print axioms bijection
#print axioms body_policy
#print axioms matched_call
#print axioms plan_used
#print axioms unmarked_call
#print axioms nonwaiting_atomic
#print axioms synchronous
#print axioms immediate_or_call
#print axioms invariant
#print axioms no_wait
#print axioms serial_transfer
end Omega.Synchronization.Compiler.DirectTransfer
