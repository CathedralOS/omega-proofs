/- Execution admission for a saved control-flow graph. The checker runs
   after decoding and resolution of reachable block and call targets.
   Ordinary computation is allowed to loop forever. -/
namespace Omega.Synchronization.Wire

-- A library may carry obligations. Executable publication requires closure.
def closedVerdict (ok : Bool) (pending : UInt64) := ok && pending == 0

theorem verdict_closed {ok pending} (valid : closedVerdict ok pending = true) :
    ok = true ∧ pending = 0 := by
  simpa [closedVerdict] using valid

-- Slot zero is reserved. Count zero has no live offsets.
def liveSpan (first count live : UInt64) : Bool :=
  count == 0 || (decide (first > 0) && decide (first ≤ live) &&
    decide (count - 1 ≤ live - first))

theorem dispatched_live {first count live : UInt64} {offset : Nat}
    (ok : liveSpan first count live = true) (within : offset < count.toNat) :
    0 < first.toNat + offset ∧ first.toNat + offset ≤ live.toNat := by
  have positive : 1 ≤ count := by
    rw [UInt64.le_iff_toNat_le]
    change 1 ≤ count.toNat
    omega
  have nonempty : count ≠ 0 := by
    intro h
    subst count
    simp at within
  simp [liveSpan, nonempty] at ok
  obtain ⟨⟨lo, hi⟩, fits⟩ := ok
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ positive,
    UInt64.toNat_sub_of_le _ _ hi] at fits
  rw [UInt64.lt_iff_toNat_lt] at lo
  rw [UInt64.le_iff_toNat_le] at hi
  change 0 < first.toNat at lo
  change count.toNat - 1 ≤ live.toNat - first.toNat at fits
  omega

def entersBody (tag : UInt8) : Bool :=
  tag == 33 || tag == 34 || tag == 182

def unproved : UInt64 := 18446744073709551615

def charge (total extra : UInt64) : UInt64 :=
  if extra < unproved - total then total + extra else unproved

theorem charge_exact {total extra : UInt64} (valid : charge total extra ≠ unproved) :
    total ≠ unproved ∧ (charge total extra).toNat = total.toNat + extra.toNat := by
  unfold charge at *
  split at valid <;> rename_i comparison
  · rw [ite_eq_left comparison, UInt64.toNat_add]
    have limit : unproved.toNat = 18446744073709551615 := rfl
    have fits : total ≤ unproved := by
      rw [UInt64.le_iff_toNat_le, limit]
      have := total.toNat_lt
      omega
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ fits] at comparison
    constructor
    · intro same
      rw [same] at comparison
      omega
    · exact Nat.mod_eq_of_lt (by omega)
  · contradiction

inductive Task (count : Nat) where
  | observe
  | enter (target : Fin count)

structure Block (count : Nat) where
  operations : List (Task count)
  left : Option (Fin count)
  right : Option (Fin count)

variable {count : Nat}
abbrev Table (count : Nat) := Fin count → UInt64
abbrev Program (count : Nat) := Fin count → Block count

def continuation (next : Option (Fin count)) : List (Task count) :=
  next.toList.map Task.enter

def edges (body : Block count) :=
  body.operations ++ continuation body.left ++ continuation body.right

-- The traversal appends newly discovered targets behind the pending
-- blocks. The processed list is reversed, matching the order of sweep.
def schedule (done : List (Fin count)) :
    List (Fin count) → List (Task count) → List (Fin count)
  | pending, [] => pending
  | pending, .observe :: rest => schedule done pending rest
  | pending, .enter t :: rest =>
    if t ∈ done ++ pending then schedule done pending rest
    else schedule done (pending ++ [t]) rest

private theorem scheduled (done pending : List (Fin count)) (work : List (Task count))
    (t : Fin count) :
    t ∈ done ++ schedule done pending work ↔ t ∈ done ++ pending ∨ .enter t ∈ work := by
  induction work generalizing pending with
  | nil => simp [schedule]
  | cons head rest ih =>
    cases head with
    | observe => simp [schedule, ih]
    | enter target =>
      rw [schedule]
      split <;> rw [ih] <;> simp only [List.mem_append, List.mem_cons,
        Task.enter.injEq] at * <;> grind

def collect (program : Program count) (done pending : List (Fin count)) :
    Nat → Option (List (Fin count))
  | 0 => if pending.isEmpty then some done else none
  | fuel + 1 =>
    match pending with
    | [] => some done
    | p :: rest =>
      collect program (p :: done) (schedule (p :: done) rest (edges (program p))) fuel

-- A completed traversal includes the original pending blocks and all
-- outgoing edges of every block it processed, including repeated edges.
private theorem drained {program : Program count} {done pending queue : List (Fin count)}
    {fuel : Nat} (ok : collect program done pending fuel = some queue) :
    (∀ i ∈ done ++ pending, i ∈ queue) ∧
    (∀ i ∈ queue, i ∉ done → ∀ t, Task.enter t ∈ edges (program i) → t ∈ queue) := by
  induction fuel generalizing done pending with
  | zero =>
    cases pending <;> simp [collect] at ok
    subst queue
    simp; grind
  | succ fuel ih =>
    cases pending with
    | nil =>
      simp [collect] at ok
      subst queue
      simp; grind
    | cons p rest =>
      rw [collect] at ok
      obtain ⟨kept, covered⟩ := ih ok
      have add : ∀ t, (t ∈ (p :: done) ++ rest ∨ Task.enter t ∈ edges (program p)) → t ∈ queue :=
        fun t mem => kept t ((scheduled _ _ _ _).mpr mem)
      constructor
      · intro i h
        apply add
        simp only [List.mem_append, List.mem_cons] at *
        grind
      · intro i hi fresh t ht
        by_cases eq : i = p
        · subst i; exact add t (.inr ht)
        · exact covered i hi (by simp [eq, fresh]) t ht

structure Closed (program : Program count) (entry : Fin count) (queue : List (Fin count)) : Prop where
  root : entry ∈ queue
  step : ∀ i ∈ queue, ∀ t, Task.enter t ∈ edges (program i) → t ∈ queue

theorem collected_closed {program : Program count} {entry : Fin count}
    {queue : List (Fin count)} {fuel : Nat}
    (ok : collect program [] [entry] fuel = some queue) : Closed program entry queue := by
  obtain ⟨kept, covered⟩ := drained ok
  exact ⟨kept entry (by simp), fun i hi => covered i hi (by simp)⟩

def weight (table : Table count) : Task count → UInt64
  | .observe => 1
  | .enter target => table target

def suffix (table : Table count) : Option (Fin count) → UInt64
  | none => 0
  | some target => table target

def cost (table : Table count) (body : Block count) :=
  body.operations.foldl (fun total task => charge total (weight table task))
    (max (suffix table body.left) (suffix table body.right))

-- Successful termination of the sweep requires an unchanged finite row
-- for every reachable block. The number of attempted rounds is immaterial.
def stable (program : Program count) (table : Table count) (queue : List (Fin count)) : Bool :=
  queue.all fun point =>
    cost table (program point) != unproved && cost table (program point) == table point

-- The queue lists the reachable blocks in scan order. The table is
-- updated in place, so later rows see all earlier writes in this pass.
def sweep (program : Program count) (table : Table count) (changed : Bool) :
    List (Fin count) → Option (Table count × Bool)
  | [] => some (table, changed)
  | point :: rest =>
    let total := cost table (program point)
    if total = unproved then none
    else
      let updated := fun x => if x = point then total else table x
      sweep program updated (if total ≠ table point then true else changed) rest

private theorem unchanged {program : Program count} {queue : List (Fin count)}
    {table result : Table count} {changed : Bool}
    (ok : sweep program table changed queue = some (result, false)) :
    changed = false ∧ table = result ∧ ∀ i ∈ queue,
      cost result (program i) ≠ unproved ∧ cost result (program i) = result i := by
  induction queue generalizing table changed with
  | nil =>
    simp [sweep] at ok
    exact ⟨ok.2, ok.1, by simp⟩
  | cons point rest ih =>
    simp only [sweep] at ok
    split at ok
    · contradiction
    · rename_i finite
      obtain ⟨status, same, rows⟩ := ih ok
      split at status
      · contradiction
      · rename_i fixed
        have row := Decidable.of_not_not fixed
        have eq : table = result := by
          rw [← same]
          funext x
          split <;> simp_all
        rw [← eq] at rows ⊢
        refine ⟨status, rfl, ?_⟩
        rw [List.forall_mem_cons]
        exact ⟨⟨finite, row⟩, rows⟩

def settle (program : Program count) (queue : List (Fin count)) (table : Table count)
    (fuel : Nat) : Option (Table count) :=
  match sweep program table false queue with
  | none => none
  | some (result, false) => some result
  | some (result, true) =>
    match fuel with
    | 0 => none
    | n+1 => settle program queue result n

theorem settled_stable {program : Program count} {queue : List (Fin count)}
    {table result : Table count} {fuel : Nat}
    (ok : settle program queue table fuel = some result) :
    stable program result queue = true := by
  rw [settle] at ok
  split at ok
  · contradiction
  · rename_i row
    cases ok
    simp only [stable, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact (unchanged row).2.2
  · cases fuel with
    | zero => contradiction
    | succ _ => exact settled_stable ok
termination_by fuel

-- Pending work includes the parent continuation and every started worker.
-- Permuting it overapproximates interleaving. Cancellation can drop work.
-- Both possible suffixes are allowed, regardless of the branch condition.
inductive Prefix (program : Program count) (entry : Fin count) :
    List (Task count) → Nat → Prop
  | start : Prefix program entry [.enter entry] 0
  | reorder {before after reads} (prior : Prefix program entry before reads)
      (perm : before.Perm after) : Prefix program entry after reads
  | cancel {task rest reads} (prior : Prefix program entry (task :: rest) reads) :
    Prefix program entry rest reads
  | read {rest reads} (prior : Prefix program entry (.observe :: rest) reads) :
    Prefix program entry rest (reads + 1)
  | enter {target rest reads next}
      (prior : Prefix program entry (.enter target :: rest) reads)
      (branch : next = (program target).left ∨ next = (program target).right) :
    Prefix program entry ((program target).operations ++ continuation next ++ rest) reads

-- Branches and pending workers use only blocks reached by the collector.
theorem prefix_covered {program : Program count} {entry : Fin count}
    {queue : List (Fin count)} (closed : Closed program entry queue)
    {stack reads} (path : Prefix program entry stack reads) :
    ∀ t, Task.enter t ∈ stack → t ∈ queue := by
  induction path with
  | start => simpa using closed.root
  | reorder _ perm ih => exact fun t ht => ih t (perm.mem_iff.mpr ht)
  | cancel _ ih | read _ ih => exact fun t ht => ih t (List.mem_cons_of_mem _ ht)
  | @enter target rest reads next _ branch ih =>
    have parent := ih target (by simp)
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with ((op | suffix) | tail)
    · exact closed.step target parent t (by simp [edges, op])
    · apply closed.step target parent t
      rcases branch with rfl | rfl <;> simp [edges, suffix]
    · exact ih t (List.mem_cons_of_mem _ tail)

def budget (table : Table count) (stack : List (Task count)) : Nat :=
  (stack.map fun task => (weight table task).toNat).sum

theorem budget_permuted (table : Table count) {before after : List (Task count)}
    (perm : before.Perm after) : budget table before = budget table after := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [budget] at ih ⊢; exact ih
  | swap => simp [budget, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem fold_exact (table : Table count) (tasks : List (Task count)) (initial : UInt64)
    (valid : tasks.foldl (fun total task => charge total (weight table task)) initial ≠ unproved) :
    initial ≠ unproved ∧
      (tasks.foldl (fun total task => charge total (weight table task)) initial).toNat =
        initial.toNat + budget table tasks := by
  induction tasks generalizing initial with
  | nil => simpa [budget] using valid
  | cons task tasks ih =>
    simp only [List.foldl_cons] at valid ⊢
    obtain ⟨ok, rest⟩ := ih _ valid
    obtain ⟨start, exactSum⟩ := charge_exact ok
    refine ⟨start, ?_⟩
    rw [rest, exactSum, Nat.add_assoc]
    simp [budget]

private theorem either_le_max (a b x : UInt64) (branch : x = a ∨ x = b) : x ≤ max a b := by
  rw [UInt64.max_def]
  split <;> rcases branch with rfl | rfl <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

theorem observations_bounded {program : Program count} {entry : Fin count}
    {queue : List (Fin count)} (closed : Closed program entry queue)
    {table : Table count} (accepted : stable program table queue = true)
    {stack reads} (path : Prefix program entry stack reads) :
    reads + budget table stack ≤ (table entry).toNat := by
  simp only [stable, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at accepted
  induction path with
  | start => simp [budget, weight]
  | reorder _ perm ih => rwa [← budget_permuted table perm]
  | cancel _ ih =>
    simp [budget] at ih ⊢
    omega
  | read _ ih =>
    simp [budget, weight] at ih ⊢
    omega
  | @enter target rest reads next prior branch ih =>
    let body := program target
    obtain ⟨finite, fixed⟩ := accepted target (prefix_covered closed prior target (by simp))
    have row := (fold_exact table body.operations
      (max (suffix table body.left) (suffix table body.right)) finite).2
    change (cost table (program target)).toNat = _ at row
    rw [fixed] at row
    have within : suffix table next ≤ max (suffix table body.left) (suffix table body.right) := by
      exact either_le_max _ _ _ (branch.imp (congrArg (suffix table)) (congrArg (suffix table)))
    have nextCost : budget table (continuation next) = (suffix table next).toNat := by
      cases next <;> simp [budget, continuation, suffix, weight]
    have combine : ∀ a b, budget table (a ++ b) = budget table a + budget table b :=
      fun a b => by simp [budget]
    rw [combine, combine, nextCost]
    rw [UInt64.le_iff_toNat_le] at within
    change reads + ((table target).toNat + budget table rest) ≤ _ at ih
    change reads + (budget table body.operations + _ + _) ≤ _
    omega

-- A task start adds the worker to the pending work just like a call.
-- It can run before or after any of the remaining actions of its parent.
def dispatch (tag : UInt8) (worker : Fin count) : List (Task count) :=
  if entersBody tag then [.enter worker] else []

theorem worker_charged {program : Program count} {entry worker : Fin count}
    {queue : List (Fin count)} (closed : Closed program entry queue)
    {table : Table count} (accepted : stable program table queue = true)
    {before after : List (Task count)} {reads}
    (path : Prefix program entry (before ++ dispatch 182 worker ++ after) reads) :
    reads + (table worker).toNat + budget table (before ++ after) ≤ (table entry).toNat := by
  have ready : Prefix program entry (.enter worker :: (before ++ after)) reads := by
    change Prefix program entry (before ++ [.enter worker] ++ after) reads at path
    rw [List.append_assoc, List.singleton_append] at path
    exact path.reorder List.perm_middle
  have bound := observations_bounded closed accepted ready
  simpa [budget, weight, Nat.add_assoc] using bound

-- No single run, or family of runs, can produce arbitrarily many reads.
theorem no_unbounded_retry {program : Program count} {queue : List (Fin count)}
    {table result : Table count} {fuel : Nat}
    {entry : Fin count} {steps : Nat} (built : collect program [] [entry] steps = some queue)
    (ok : settle program queue table fuel = some result) :
    ¬ (∀ n : Nat, ∃ stack reads, Prefix program entry stack reads ∧ n ≤ reads) := by
  intro retry
  obtain ⟨stack, reads, path, many⟩ := retry ((result entry).toNat + 1)
  have bound := observations_bounded (collected_closed built) (settled_stable ok) path
  omega

end Omega.Synchronization.Wire

#print axioms Omega.Synchronization.Wire.collected_closed
#print axioms Omega.Synchronization.Wire.prefix_covered
#print axioms Omega.Synchronization.Wire.dispatched_live
#print axioms Omega.Synchronization.Wire.worker_charged
#print axioms Omega.Synchronization.Wire.budget_permuted
#print axioms Omega.Synchronization.Wire.verdict_closed
#print axioms Omega.Synchronization.Wire.settled_stable
#print axioms Omega.Synchronization.Wire.charge_exact
#print axioms Omega.Synchronization.Wire.observations_bounded
#print axioms Omega.Synchronization.Wire.no_unbounded_retry
