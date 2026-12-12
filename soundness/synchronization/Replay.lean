import Interrupt
import Wire
import Extraction

namespace Omega.Synchronization.Replay

-- Natural values represent unsigned fields after widening. The producer
-- must check the range of a field before narrowing it to a stored row.
structure Step where
  owner : Nat
  op : Nat
  flags : Nat
  ty : Nat
  invoke : Nat
  dst : Nat
  a : Nat
  b : Nat
  imm : Nat
  contract : Nat
  source_ty : Nat
  source_elem : Nat
  dest_ty : Nat
  dest_elem : Nat

def sameStep (x y : Step) : Bool :=
  x.owner == y.owner && x.op == y.op && x.flags == y.flags && x.ty == y.ty &&
  x.invoke == y.invoke && x.dst == y.dst && x.a == y.a && x.b == y.b &&
  x.imm == y.imm && x.contract == y.contract && x.source_ty == y.source_ty &&
  x.source_elem == y.source_elem && x.dest_ty == y.dest_ty && x.dest_elem == y.dest_elem

theorem step_exact (x y : Step) : sameStep x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameStep, and_assoc]

structure Block where
  start : Nat
  len : Nat
  term : Nat
  flags : Nat

def sameBlock (x y : Block) : Bool :=
  x.start == y.start && x.len == y.len && x.term == y.term && x.flags == y.flags

structure Arg where
  value : Nat
  offset : Nat
  ty : Nat
  elem : Nat

def sameArg (x y : Arg) : Bool :=
  x.value == y.value && x.offset == y.offset && x.ty == y.ty && x.elem == y.elem

-- These lists are the live slices selected by the header. Storage offsets
-- may differ. Both slices have to end at the same index.
def sameSlice {α : Type} (test : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: xs, b :: ys => test a b && sameSlice test xs ys
  | _, _ => false

private theorem slice_exact {α : Type} {test : α → α → Bool}
    (exactRow : ∀ a b, test a b = true ↔ a = b) (xs ys : List α) :
    sameSlice test xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sameSlice]
  | cons a xs ih => cases ys <;> simp [sameSlice, exactRow, ih]

structure Body where
  params : Nat
  places : Nat
  vals : Nat
  result : Nat
  resultElem : Nat
  steps : List Step
  blocks : List Block
  args : List Arg

def sameHeader (x y : Body) : Bool :=
  x.steps.length == y.steps.length && x.blocks.length == y.blocks.length &&
  x.args.length == y.args.length &&
  x.params == y.params && x.places == y.places && x.vals == y.vals &&
  x.result == y.result && x.resultElem == y.resultElem

def sameBody (x y : Body) : Bool :=
  sameHeader x y &&
  sameSlice sameStep x.steps y.steps && sameSlice sameBlock x.blocks y.blocks &&
  sameSlice sameArg x.args y.args

theorem body_exact (x y : Body) : sameBody x y = true ↔ x = y := by
  have blocks (a b : Block) : sameBlock a b = true ↔ a = b := by
    cases a; cases b; simp [sameBlock, and_assoc]
  have args (a b : Arg) : sameArg a b = true ↔ a = b := by
    cases a; cases b; simp [sameArg, and_assoc]
  cases x
  cases y
  simp [sameBody, sameHeader, slice_exact step_exact, slice_exact blocks, slice_exact args, and_assoc]
  grind

def publishable (g : Order.Graph) (irq : Interrupt.Summary) (ok retained : Bool) (pending : UInt64) (active : Bool)
    (root checkedRoot id checkedId : Nat) (matchesBody matchesLocal : Bool) : Bool :=
  Wire.closedVerdict ok pending && retained && Order.closed (Interrupt.augment g irq) && Interrupt.disjoint irq &&
    if active then checkedRoot == root && checkedId == id && matchesBody
    else checkedRoot == 0 && checkedId == 0 && matchesLocal

-- Bind a replay to the checked selection and, at provider-aware sealing,
-- to the current selection. The argument field is the compiler's slot
-- key. This does not assert that hashing the source arguments is injective.
structure Binding where
  slot : Nat
  arguments : Nat
  target : Nat
  kind : Nat
  implementation : Nat

structure Providers where
  bound : Bool
  entry : Nat
  target : Nat
  open_slots : Bool
  plan : Nat
  domain : Nat
  task_limit : Nat
  stack_limit : Nat
  bindings : List Binding

def sameBinding (a b : Binding) : Bool :=
  a.slot == b.slot && a.arguments == b.arguments && a.target == b.target &&
  a.kind == b.kind && a.implementation == b.implementation

def sameProviders (a b : Providers) : Bool :=
  if a.bound && b.bound && decide (a.bindings.length < 64) &&
    a.bindings.length == b.bindings.length && a.entry == b.entry &&
    a.target == b.target && a.open_slots == b.open_slots && a.plan == b.plan &&
    a.domain == b.domain && a.task_limit == b.task_limit && a.stack_limit == b.stack_limit
  then sameSlice sameBinding a.bindings b.bindings else false

theorem providers_exact (a b : Providers) :
    sameProviders a b = true ↔ a.bound = true ∧ a.bindings.length < 64 ∧ a = b := by
  have binding (x y : Binding) : sameBinding x y = true ↔ x = y := by
    cases x; cases y; simp [sameBinding, and_assoc]
  cases a; cases b
  simp [sameProviders, slice_exact binding, and_assoc]
  grind

-- A one-based table has an arbitrary stale tail. Walk the live rows in
-- the same descending order as save_bindings and the comparison loop.
structure Table where
  ok : Bool
  entry_decl : Nat
  active_target : Nat
  allow_unbound : Bool
  task_runtime_plan_mask : Nat
  task_runtime_authority_domain : Nat
  task_runtime_wcsu_limit : Nat
  wcsu_limit_bytes : Nat
  count : Nat
  slot_decl : Nat → Nat
  slot_arg_hash : Nat → Nat
  target_id : Nat → Nat
  prov_kind : Nat → Nat
  prov_decl : Nat → Nat

def bindingAt (t : Table) (i : Nat) : Binding :=
  ⟨t.slot_decl i, t.slot_arg_hash i, t.target_id i, t.prov_kind i, t.prov_decl i⟩

def liveRows (row : Nat → Binding) : Nat → List Binding
  | 0 => []
  | n+1 => row (n+1) :: liveRows row n

def capture (t : Table) : Option Providers :=
  if t.ok && decide (t.count < 64) then
    some ⟨true, t.entry_decl, t.active_target, t.allow_unbound, t.task_runtime_plan_mask,
      t.task_runtime_authority_domain, t.task_runtime_wcsu_limit, t.wcsu_limit_bytes,
      liveRows (bindingAt t) t.count⟩
  else none

private theorem live_length (row n) : (liveRows row n).length = n := by
  induction n <;> simp_all [liveRows]

private theorem live_eq {a b : Nat → Binding} {n m i : Nat}
    (h : liveRows a n = liveRows b m) (pos : 0 < i) (within : i ≤ n) : a i = b i := by
  have length := congrArg List.length h
  simp only [live_length] at length
  subst m
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨first, tail⟩ := List.cons.inj h
    by_cases eq : i = n+1
    · exact eq.symm ▸ first
    · exact ih (by omega) tail

theorem live_selection {a b : Table} {old now : Providers}
    (earlier : capture a = some old) (current : capture b = some now)
    (equal : sameProviders old now = true) :
    a.ok = true ∧ b.ok = true ∧ a.count < 64 ∧ a.count = b.count ∧
    a.entry_decl = b.entry_decl ∧ a.active_target = b.active_target ∧
    a.allow_unbound = b.allow_unbound ∧ a.task_runtime_plan_mask = b.task_runtime_plan_mask ∧
    a.task_runtime_authority_domain = b.task_runtime_authority_domain ∧
    a.task_runtime_wcsu_limit = b.task_runtime_wcsu_limit ∧ a.wcsu_limit_bytes = b.wcsu_limit_bytes ∧
    ∀ i, 0 < i → i ≤ a.count → bindingAt a i = bindingAt b i := by
  unfold capture at earlier current
  split at earlier <;> try contradiction
  rename_i left
  split at current <;> try contradiction
  rename_i right
  obtain rfl := Option.some.inj earlier
  obtain rfl := Option.some.inj current
  have same := ((providers_exact _ _).mp equal).2.2
  simp only [Providers.mk.injEq, true_and] at same
  obtain ⟨entry, target, policy, plan, domain, task, stack, rows⟩ := same
  have count := congrArg List.length rows
  simp only [live_length] at count
  simp only [Bool.and_eq_true, decide_eq_true_eq] at left right
  exact ⟨left.1, right.1, left.2, count, entry, target, policy, plan, domain, task, stack,
    fun _ pos within => live_eq rows pos within⟩

def withProviders (g : Order.Graph) (irq : Interrupt.Summary) (ok retained : Bool)
    (pending : UInt64) (active : Bool) (root checkedRoot id checkedId : Nat)
    (sameSelection matchesBody matchesLocal : Bool) : Bool :=
  publishable g irq ok retained pending active root checkedRoot id checkedId
    (sameSelection && matchesBody) matchesLocal

def sealProviders (base matchesProviders : Bool) (status : Nat) : Bool :=
  if !base then base
  else if matchesProviders then (if status == 0 then base else false)
  else false

theorem sealed_selection {base status} {checked : Providers} {live : Table}
    (pass : sealProviders base ((capture live).any (sameProviders checked)) status = true) :
    base = true ∧ status = 0 ∧ capture live = some checked := by
  cases h : capture live with
  | none => cases base <;> simp [sealProviders, h] at pass
  | some now =>
    cases base <;> simp [sealProviders, h, providers_exact] at pass
    exact ⟨rfl, pass.2, by rw [pass.1.2.2]⟩

theorem published_selection {g irq ok retained pending root checkedRoot id checkedId localOk}
    {stored checked current : Providers} {saved body : Body}
    (accepted : withProviders g irq ok retained pending true root checkedRoot id checkedId
      (sameProviders stored checked) (sameBody saved body) localOk = true)
    (sealed : sameProviders checked current = true) :
    stored.bound = true ∧ stored = current ∧ saved = body := by
  have route := (Bool.and_eq_true _ _ |>.mp accepted).2
  simp only [↓reduceIte, Bool.and_eq_true, providers_exact, body_exact] at route
  exact ⟨route.2.1.1, route.2.1.2.2.trans ((providers_exact _ _).mp sealed).2.2, route.2.2⟩

def covers (available required : Order.Mask) := (available &&& required) == required

def retainedRows (g old : Order.Graph) : Nat → Bool
  | 0 => true
  | i+1 => covers (g.edges (i+1)) (old.edges (i+1)) && retainedRows g old i

def retains (g old : Order.Graph) (irq saved : Interrupt.Summary) (bound : Bool) :=
  !bound || (covers irq.handler saved.handler && covers irq.thread saved.thread &&
    retainedRows g old 15)

private theorem kept_bit {a b bit : Order.Mask} (has : covers a b = true)
    (present : b &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  rw [covers, beq_iff_eq] at has
  intro empty
  apply present
  rw [← has, BitVec.and_comm a, BitVec.and_assoc, empty]
  exact BitVec.and_zero

private theorem kept_row {g old i n} (valid : retainedRows g old n = true)
    (lo : 0 < i) (hi : i ≤ n) : covers (g.edges i) (old.edges i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [retainedRows, Bool.and_eq_true] at valid
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact valid.1
    · exact ih valid.2 (Nat.le_of_lt_succ lt)

-- Retaining masks separately preserves edges introduced by any previously
-- possible combination of a visible lock and a handler request.
theorem keeps_dependencies {g old irq saved}
    (valid : retains g old irq saved true = true) {i : Nat}
    (lo : 0 < i) (hi : i ≤ 15) :
    covers ((Interrupt.augment g irq).edges i) ((Interrupt.augment old saved).edges i) = true := by
  simp [retains] at valid
  obtain ⟨⟨handlers, exposed⟩, rows⟩ := valid
  have direct := kept_row rows lo hi
  cases i with
  | zero => omega
  | succ i =>
    simp only [Interrupt.augment, Interrupt.row, bne_iff_ne]
    split <;> split
    all_goals
      first
      | exact direct
      | rename_i hidden shown
        exact False.elim (hidden (kept_bit exposed shown))
      | rw [covers, beq_iff_eq] at direct handlers ⊢
        apply BitVec.eq_of_getLsbD_eq
        intro j _
        have a := congrArg (fun m : Order.Mask => m.getLsbD j) direct
        have b := congrArg (fun m : Order.Mask => m.getLsbD j) handlers
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at a b ⊢
        grind

theorem published_dependency {g old irq saved ok pending active root checkedRoot id checkedId
    matchesBody matchesLocal}
    (accepted : publishable g irq ok (retains g old irq saved true) pending active
      root checkedRoot id checkedId matchesBody matchesLocal = true)
    {x y} (recorded : Order.indexed (Interrupt.augment old saved) x y = true) :
    (g.rank y).toNat < (g.rank x).toNat := by
  simp only [publishable, Bool.and_eq_true] at accepted
  have kept := accepted.1.1.1.2
  apply Order.strict_descent accepted.1.1.2
  simp only [Order.indexed, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at recorded ⊢
  exact ⟨recorded.1, kept_bit (keeps_dependencies kept recorded.1.1.1.1 recorded.1.1.1.2) recorded.2⟩

-- For a verdict bound to a nonzero entry, deactivating the replay
-- cannot downgrade it to an ordinary, context-free verdict.
theorem preserves {g irq ok retained pending active root checkedRoot id checkedId matchesLocal} {stored current : Body}
    (bound : checkedRoot ≠ 0)
    (accepted : publishable g irq ok retained pending active root checkedRoot id checkedId
      (sameBody stored current) matchesLocal = true) :
    active = true ∧ ok = true ∧ pending = 0 ∧ checkedRoot = root ∧
    checkedId = id ∧ stored = current := by
  obtain ⟨checked, route⟩ := Bool.and_eq_true _ _ |>.mp accepted
  obtain ⟨closed, _⟩ := Bool.and_eq_true _ _ |>.mp checked
  obtain ⟨valid, done⟩ := Wire.verdict_closed (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp closed).1).1
  cases active <;> simp [bound, valid, done, body_exact, and_assoc] at route ⊢
  exact route

-- Unbound local verdicts can only publish bodies without these protocol
-- operations. Test all rows, including erasures and ignored attempts.
def protocol (op : Nat) : Bool :=
  (decide (op ≥ 170) && decide (op ≤ 176)) || (decide (op ≥ 71) && decide (op ≤ 76)) ||
    op == 147 || op == 148 || op == 13 || op == 110 || op == 111 || op == 150 ||
    op == 152 || (decide (op ≥ 121) && decide (op ≤ 126))

def plain (steps : List Step) := steps.all fun step => !protocol step.op

def localRoute (owner id : Nat) (fits isPlain equal : Bool) : Bool :=
  if owner == 0 then isPlain
  else if decide (id > 0) && decide (id < 4096) && owner == id && fits then equal
  else false

theorem plain_exact {steps : List Step} : plain steps = true ↔
    ∀ step ∈ steps, protocol step.op = false := by
  simp [plain]

theorem local_evidence {g irq ok retained pending root checkedRoot id checkedId matchesBody owner fits}
    {stored current : Body}
    (accepted : publishable g irq ok retained pending false root checkedRoot id checkedId matchesBody
      (localRoute owner id fits (plain current.steps) (sameBody stored current)) = true) :
    (owner = 0 ∧ ∀ step ∈ current.steps, protocol step.op = false) ∨
    (owner = id ∧ id > 0 ∧ id < 4096 ∧ fits = true ∧ stored = current) := by
  have route := (Bool.and_eq_true _ _ |>.mp accepted).2
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at route
  have verified := route.2
  unfold localRoute at verified
  split at verified
  · exact Or.inl ⟨beq_iff_eq.mp (by assumption), plain_exact.mp verified⟩
  · split at verified
    · rename_i valid
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
      exact Or.inr ⟨valid.1.2, valid.1.1.1, valid.1.1.2, valid.2, (body_exact _ _).mp verified⟩
    · contradiction

-- A live protocol operation forces the exact body on either route. In
-- particular, neither a stale rank nor a changed branch can be authorized
-- by the earlier verdict of a forward-only leaf.
theorem published_protocol {g irq ok retained pending active root checkedRoot id checkedId owner fits}
    {stored current : Body}
    (accepted : publishable g irq ok retained pending active root checkedRoot id checkedId
      (sameBody stored current)
      (localRoute owner id fits (plain current.steps) (sameBody stored current)) = true)
    {step : Step} (member : step ∈ current.steps) (relevant : protocol step.op = true) :
    stored = current := by
  cases active with
  | true =>
    have route := (Bool.and_eq_true _ _ |>.mp accepted).2
    exact (body_exact _ _).mp (Bool.and_eq_true _ _ |>.mp route).2
  | false =>
    rcases local_evidence accepted with ⟨_, absent⟩ | ⟨_, _, _, _, same⟩
    · rw [absent step member] at relevant
      contradiction
    · exact same

example : localRoute 0 1 true false true = false := by decide
example : localRoute 2 1 true true true = false := by decide
example : localRoute 1 1 true false false = false := by decide
example : localRoute 1 1 true false true = true := by decide

-- A successful publication, including one that needs no private replay,
-- must check the current product graph. Older verdicts do not bypass it.
theorem published_order {g irq ok retained pending active root checkedRoot id checkedId matchesBody matchesLocal}
    (accepted : publishable g irq ok retained pending active root checkedRoot id checkedId matchesBody matchesLocal = true)
    {n : Nat} {program : Fin n → Workers.Code} {state : Workers.State n}
    (scan : Extraction.check (Interrupt.augment g irq) program = true)
    (path : Workers.Reaches program state) (group : Fin n → Prop)
    (blocked : ∀ worker, group worker → Workers.Blocked state group worker) :
    ∀ worker, ¬ group worker := by
  obtain ⟨checked, _⟩ := Bool.and_eq_true _ _ |>.mp accepted
  obtain ⟨ordered, _⟩ := Bool.and_eq_true _ _ |>.mp checked
  exact Order.deadlock_free (Bool.and_eq_true _ _ |>.mp ordered).2 (Extraction.coverage scan) path group blocked

-- The thread may have enabled interrupts long after acquisition. Any
-- previously recorded exposure also counts at the publication boundary.
theorem published_interrupts {g ok retained pending active root checkedRoot id checkedId matchesBody matchesLocal}
    {events : List Interrupt.Observation} {initial : Interrupt.Summary}
    (accepted : publishable g (events.foldl Interrupt.record initial) ok retained pending active
      root checkedRoot id checkedId matchesBody matchesLocal = true)
    {requested held : Interrupt.Mask} (handler : .handler requested ∈ events)
    (exposure : .unmasked held ∈ events) : requested &&& held = 0 := by
  obtain ⟨checked, _⟩ := Bool.and_eq_true _ _ |>.mp accepted
  exact Interrupt.no_conflict (Bool.and_eq_true _ _ |>.mp checked).2
    (Interrupt.collected handler) (Interrupt.collected exposure)

end Omega.Synchronization.Replay

#print axioms Omega.Synchronization.Replay.step_exact
#print axioms Omega.Synchronization.Replay.body_exact
#print axioms Omega.Synchronization.Replay.preserves
#print axioms Omega.Synchronization.Replay.published_order
#print axioms Omega.Synchronization.Replay.published_interrupts
#print axioms Omega.Synchronization.Replay.plain_exact
#print axioms Omega.Synchronization.Replay.local_evidence
#print axioms Omega.Synchronization.Replay.published_protocol
#print axioms Omega.Synchronization.Replay.keeps_dependencies
#print axioms Omega.Synchronization.Replay.published_dependency

#print axioms Omega.Synchronization.Replay.providers_exact
#print axioms Omega.Synchronization.Replay.published_selection
#print axioms Omega.Synchronization.Replay.live_selection
#print axioms Omega.Synchronization.Replay.sealed_selection
