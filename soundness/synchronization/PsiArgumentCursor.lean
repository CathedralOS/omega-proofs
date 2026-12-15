import Init

namespace Omega.Synchronization.Compiler.ArgumentCursor

-- One installation, one cursor table. The model starts at the validated
-- adapter call. An actor is a caller, not a descriptor. No scheduler
-- fairness or bound on the number of competing callers is needed.
inductive Request where
  | open (spare : Nat)
  | read
  | close
  deriving DecidableEq

def limit : Nat := 2147483648 - 1000

-- Count metadata entries inspected or copied, plus a final slot update.
-- Use the worst case for each open, including a full copy on growth.
def work : Request → Nat → Nat
  | .open _, slots => 2 * slots + 1
  | .read, _ | .close, _ => 1

inductive After where
  | returned
  | allocate (capacity : Nat)
  deriving DecidableEq

-- Growing can race another open. To need another allocation, the now
-- full table has to be at least as large as the previous spare buffer.
inductive Plan : Request → Nat → After → Prop where
  | finish : Plan request slots .returned
  | grow (full : spare ≤ slots) (room : slots < limit)
      (larger : slots < capacity) : Plan (.open spare) slots (.allocate capacity)

-- A visit sees the size chosen by the actual table, which may have
-- changed since the previous visit. Full means no free slot and no
-- unused capacity. The spare allocation may round up by any amount.
structure Table where
  slots : Nat
  bound : slots ≤ limit
  full : Bool
  capacity : Nat
  larger : slots < capacity

def Table.after (table : Table) : Request → After
  | .open spare =>
    if table.full ∧ spare ≤ table.slots ∧ table.slots < limit then
      .allocate table.capacity
    else .returned
  | _ => .returned

theorem Table.plan (table : Table) (op : Request) :
    Plan op table.slots (table.after op) := by
  cases op with
  | «open» spare =>
    simp only [after]
    split
    · next h => exact .grow h.2.1 h.2.2 table.larger
    · exact .finish
  | _ => exact .finish

inductive Phase where
  | idle
  | waiting (request : Request)
  | inside (remaining : Nat) (resume : After)
  | allocating (capacity : Nat)
  deriving DecidableEq

abbrev State := Nat → Phase

def put (s : State) (i : Nat) (p : Phase) : State :=
  fun j => if j = i then p else s j

def Holds (s : State) (i : Nat) : Prop := ∃ n r, s i = .inside n r
def Free (s : State) : Prop := ∀ i, ¬ Holds s i

def resume : After → Phase
  | .returned => .idle
  | .allocate capacity => .allocating capacity

-- One step of a particular caller. Admission and completion can fail,
-- but a healthy contended lock cannot manufacture a failed operation.
-- An allocating caller has released the lock. Its completion depends on
-- the host allocator, outside this internal wait relation.
inductive Step (poison : Bool) (table : Table) (s : State) (i : Nat) : State → Prop where
  | request (ready : s i = .idle) (op : Request) :
      Step poison table s i (put s i (.waiting op))
  | acquire (healthy : poison = false) (pending : s i = .waiting op) (available : Free s) :
      Step poison table s i (put s i (.inside (work op table.slots) (table.after op)))
  | poisoned (fault : poison = true) (pending : s i = .waiting op) (available : Free s) :
      Step poison table s i (put s i .idle)
  | metadata (holding : s i = .inside (n + 1) next) :
      Step poison table s i (put s i (.inside n next))
  | unlock (holding : s i = .inside 0 next) :
      Step poison table s i (put s i (resume next))
  | allocated (ready : s i = .allocating size) :
      Step poison table s i (put s i (.waiting (.open size)))

inductive Reachable : State → Prop where
  | init : Reachable (fun _ => .idle)
  | step : Reachable s → Step poison table s i t → Reachable t

def Invariant (s : State) : Prop :=
  (∀ i j, Holds s i → Holds s j → i = j) ∧
  ∀ i n r, s i = .inside n r → n ≤ 2 * limit + 1

private theorem other {s t i} (step : Step poison table s i t) {j} (different : j ≠ i) :
    t j = s j := by
  cases step <;> simp [put, different]

private theorem updated {s t i} (inv : Invariant s) (step : Step poison table s i t)
    {n r} (held : t i = .inside n r) :
    n ≤ 2 * limit + 1 ∧ ∀ j, Holds s j → j = i := by
  cases step with
  | acquire _ pending free =>
    have bound := table.bound
    simp [put] at held
    refine ⟨?_, fun j has => False.elim (free j has)⟩
    rw [← held.1]
    unfold work
    split <;> omega
  | metadata holding =>
    simp [put] at held
    have left := inv.2 _ _ _ holding
    exact ⟨by omega, fun j has => inv.1 j i has ⟨_,_,holding⟩⟩
  | @unlock next _ => cases next <;> simp [put,resume] at held
  | _ => simp [put] at held

theorem invariant {s} (reached : Reachable s) : Invariant s := by
  induction reached with
  | init => simp [Invariant, Holds]
  | @step s poison table i t _ step ih =>
    constructor
    · rintro j k ⟨n,r,hj⟩ ⟨m,q,hk⟩
      by_cases left : j = i
      · subst j
        by_cases right : k = i
        · exact right.symm
        rw [other step right] at hk
        exact ((updated ih step hj).2 k ⟨_,_,hk⟩).symm
      rw [other step left] at hj
      by_cases right : k = i
      · subst k
        exact (updated ih step hk).2 j ⟨_,_,hj⟩
      rw [other step right] at hk
      exact ih.1 j k ⟨_,_,hj⟩ ⟨_,_,hk⟩
    · intro j n r held
      by_cases eq : j = i
      · subst j
        exact (updated ih step held).1
      rw [other step eq] at held
      exact ih.2 j n r held

theorem contention {s i req j} (pending : s i = Phase.waiting req)
    (owner : Holds s j) : ¬ ∃ t, Step poison table s i t := by
  rintro ⟨t,step⟩
  cases step <;> simp_all [Free] <;> grind

-- Regardless of how long a caller was queued, healthy acquisition can
-- only enter its own critical section. Other callers leave it pending.
theorem no_busy_error {s t i j req} (pending : s i = Phase.waiting req)
    (step : Step false table s j t) :
    (i ≠ j ∧ t i = .waiting req) ∨
    (i = j ∧ t i = .inside (work req table.slots) (table.after req)) := by
  by_cases same : i = j
  · subst j
    right
    refine ⟨rfl,?_⟩
    cases step with
    | acquire _ wait _ => rw [pending] at wait; cases wait; simp [put]
    | _ => simp_all
  · exact .inl ⟨same, (other step same).trans pending⟩

theorem growth {spare slots capacity} (plan : Plan (.open spare) slots (.allocate capacity)) :
    capacity > spare ∧ limit - capacity < limit - spare := by
  cases plan
  omega

-- In the absence of a schedule for this caller its private control
-- state does not change. Every one of its own held steps reduces rank.
def rank : Phase → Nat
  | .inside remaining _ => remaining + 1
  | _ => 0

theorem owner_step {s i} (owner : Holds s i) :
    (∃ t, Step poison table s i t) ∧
    (∀ t, Step poison table s i t → rank (t i) < rank (s i)) ∧
    (∀ j t, j ≠ i → Step poison table s j t → t i = s i) := by
  obtain ⟨n,r,held⟩ := owner
  refine ⟨?_,?_,fun _ _ diff step => other step (Ne.symm diff)⟩
  · cases n with
    | zero => exact ⟨_,.unlock held⟩
    | succ _ => exact ⟨_,.metadata held⟩
  · intro t step
    cases step with
    | metadata h => simp [put,h,rank]
    | unlock h => rw [h] at held; cases held; cases r <;> simp [put,h,resume,rank]
    | _ => simp_all

-- A nonempty group of blocked actors closed under internal suppliers.
-- Activity by another, unrelated actor cannot excuse a partial deadlock.
def ClosedWait (poison : Bool) (table : Table) (s : State) : Prop :=
  ∃ members : Nat → Prop, (∃ i, members i) ∧
    ∀ i, members i → s i ≠ .idle ∧ (¬ ∃ t, Step poison table s i t) ∧ ∀ j, Holds s j → members j

theorem no_closed_wait (poison : Bool) (table : Table) (s : State) : ¬ ClosedWait poison table s := by
  rintro ⟨members,⟨i,inside⟩,blocked⟩
  obtain ⟨busy,stuck,closed⟩ := blocked i inside
  have free : Free s := fun j owner => (blocked j (closed j owner)).2.1 (owner_step (poison := poison) (table := table) owner).1
  cases h : s i with
  | idle => exact busy h
  | waiting op =>
    cases poison with
    | false => exact stuck ⟨_,.acquire rfl h free⟩
    | true => exact stuck ⟨_,.poisoned rfl h free⟩
  | inside _ _ => exact free i ⟨_,_,h⟩
  | allocating _ => exact stuck ⟨_,.allocated h⟩

-- A read advances by exactly the number of bytes subsequently copied.
-- The guest slice and the immutable payload are accessed after unlock.
def takeCount (offset length requested : Nat) := min requested (length - min offset length)

theorem read_bounds {offset length : Nat} (valid : offset ≤ length) (requested : Nat) :
    takeCount offset length requested ≤ requested ∧
    offset + takeCount offset length requested ≤ length ∧
    (takeCount offset length requested = 0 ↔ offset = length ∨ requested = 0) := by
  unfold takeCount
  omega

-- Linearization order is the order in which the guard is held, not
-- the order in which copies finish. Between open and close, each
-- successful read reserves [old, advance length old count).
def advance (length offset requested : Nat) : Nat :=
  offset + takeCount offset length requested

-- Any finite prefix of any such order consumes exactly this prefix
-- of the payload, even for zero lengths, truncation and repeated EOF.
theorem read_prefix {offset length : Nat} (valid : offset ≤ length) (sizes : List Nat) :
    sizes.foldl (advance length) offset = min length (offset + sizes.sum) := by
  induction sizes generalizing offset with
  | nil => simp [Nat.min_eq_right valid]
  | cons size rest ih =>
    rw [List.foldl_cons, ih (offset := advance length offset size) (read_bounds valid size).2.1, List.sum_cons]
    unfold advance takeCount
    omega

#print axioms Table.plan
#print axioms invariant
#print axioms contention
#print axioms no_busy_error
#print axioms growth
#print axioms owner_step
#print axioms no_closed_wait
#print axioms read_bounds
#print axioms read_prefix

end Omega.Synchronization.Compiler.ArgumentCursor
