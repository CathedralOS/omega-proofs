import LockKernels
import Order

namespace Omega.Synchronization.Workers

variable {n : Nat} {program : Fin n → Code} {state : State n}

def NoChain (allows : Nat → Nat → Bool) : Prop :=
  ∀ held : Nat → Prop, (∀ x, held x → ∃ y, allows x y = true ∧ held y) → ∀ x, ¬ held x

-- This is the bridge from the operational semantics to the two graph
-- algorithms. A waiter may have no holds. Its blocker necessarily has one.
theorem from_kernel {allows : Nat → Nat → Bool}
    (checked : checkEdges allows program = true)
    (kernel : NoChain allows)
    (path : Reaches program state) (group : Fin n → Prop)
    (closed : ∀ worker, group worker → Blocked state group worker) :
    ∀ worker, ¬ group worker := by
  have waits := blocked_acquisition checked path group closed
  let held := fun x => ∃ owner, group owner ∧ x ∈ (state owner).held
  have chain : ∀ x, held x → ∃ y, allows x y = true ∧ held y := by
    rintro x ⟨worker, member, owns⟩
    obtain ⟨y, owner, stuck, busy, required⟩ := waits worker member
    exact ⟨y, required x owns, owner, stuck, busy⟩
  intro worker member
  obtain ⟨lock, owner, stuck, busy, _⟩ := waits worker member
  exact kernel held chain lock ⟨owner, stuck, busy⟩

def recorded (edges : List Rust.Edge) (before after : Nat) : Bool :=
  edges.any fun edge => edge.before == before && edge.after == after

def rustCheck (edges : List Rust.Edge) (rank : List Nat) (code : Fin n → Code) :=
  checkEdges (recorded edges) code && edges.all (Rust.certifiesLockEdge rank)

theorem rust_ordered {edges : List Rust.Edge} {rank : List Nat}
    (ordered : edges.all (Rust.certifiesLockEdge rank) = true) :
    NoChain (recorded edges) := by
  intro held chain
  apply Rust.no_closed_chain ordered
  intro x stuck
  obtain ⟨y, edge, busy⟩ := chain x stuck
  simp only [recorded, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at edge
  obtain ⟨row, member, source, target⟩ := edge
  exact ⟨row, member, source, y, Or.inl target.symm, busy⟩

theorem rust_deadlock_free {edges : List Rust.Edge} {rank : List Nat}
    (accepted : rustCheck edges rank program = true)
    (path : Reaches program state) (group : Fin n → Prop)
    (closed : ∀ worker, group worker → Blocked state group worker) :
    ∀ worker, ¬ group worker := by
  obtain ⟨checked, ordered⟩ := Bool.and_eq_true _ _ |>.mp accepted
  exact from_kernel checked (rust_ordered ordered) path group closed

-- Check both endpoints before constructing a bit, even if there are fewer
-- than 64 locks. A truncated node can otherwise hide a real cycle.
def indexed (count : Nat) (edges : List (Nat × Nat)) (x y : Nat) :=
  decide (x < count) && decide (y < count) && edges.contains (x, y)

def compactCheck (count : Nat) (edges : List (Nat × Nat))
    (aliases : Nat → Compact.Mask) (code : Fin n → Code) :=
  decide (count ≤ 64) && checkEdges (indexed count edges) code &&
    Compact.rankLayers (Compact.expand aliases count edges) count
      (Compact.collect Compact.bit count 0) count

theorem compact_ordered {count : Nat} {edges : List (Nat × Nat)}
    {aliases : Nat → Compact.Mask} (fits : count ≤ 64)
    (ordered : Compact.rankLayers (Compact.expand aliases count edges) count
      (Compact.collect Compact.bit count 0) count = true) :
    NoChain (indexed count edges) := by
  intro held chain
  simp only [indexed, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at chain
  apply Compact.expanded_chain_impossible fits ordered
  · intro x stuck
    obtain ⟨_, ⟨⟨valid, _⟩, _⟩, _⟩ := chain x stuck
    exact valid
  · intro x stuck
    obtain ⟨y, ⟨⟨_, valid⟩, member⟩, busy⟩ := chain x stuck
    exact ⟨y, y, member, valid, Or.inl rfl, busy⟩

theorem compact_deadlock_free {count : Nat} {edges : List (Nat × Nat)}
    {aliases : Nat → Compact.Mask} (accepted : compactCheck count edges aliases program = true)
    (path : Reaches program state) (group : Fin n → Prop)
    (closed : ∀ worker, group worker → Blocked state group worker) :
    ∀ worker, ¬ group worker := by
  simp only [compactCheck, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨fits, checked⟩, ordered⟩ := accepted
  exact from_kernel checked (compact_ordered fits ordered) path group closed

theorem ranked {allows : Nat → Nat → Bool} (rank : Nat → Nat)
    (decreases : ∀ {x y}, allows x y = true → rank y < rank x) : NoChain allows := by
  intro held chain
  have exclude : ∀ limit x, rank x < limit → ¬ held x := by
    intro limit
    induction limit with
    | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ limit ih =>
      intro x below stuck
      obtain ⟨y, link, busy⟩ := chain x stuck
      exact ih y (Nat.lt_of_lt_of_le (decreases link)
        (Nat.le_of_lt_succ below)) busy
  exact fun x => exclude _ x (Nat.lt_succ_self _)

theorem publication_ordered {graph : Order.Graph} (ok : Order.closed graph = true) :
    NoChain (Order.indexed graph) :=
  ranked (fun x => (graph.rank x).toNat) (Order.strict_descent ok)

-- Each resource instance has a stable class. Within one class, both
-- instances must have globally comparable ranks in a bounded order.
-- Across classes the edge is compulsory, regardless of the two ranks.
def instances {bound : Nat} (allows : Nat → Nat → Bool) (classOf : Nat → Nat)
    (rank : Nat → Option (Fin bound)) (x y : Nat) : Bool :=
  if classOf x == classOf y then
    match rank x, rank y with
    | some a, some b => decide (a.val < b.val)
    | _, _ => false
  else allows (classOf x) (classOf y)

theorem instance_ordered {allows : Nat → Nat → Bool} (ordered : NoChain allows)
    {bound : Nat} (classOf : Nat → Nat) (rank : Nat → Option (Fin bound)) :
    NoChain (instances allows classOf rank) := by
  intro held chain
  let busy := fun c => ∃ x, held x ∧ classOf x = c
  -- A chain that stays within one class would eventually exceed the
  -- rank bound. Compress that finite segment to a single class edge.
  let level := fun x => ((rank x).map Fin.val).getD 0
  have next : ∀ x, held x →
      (∃ c, allows (classOf x) c = true ∧ busy c) ∨
      ∃ y, held y ∧ classOf x = classOf y ∧ level x < level y ∧ level y < bound := by
    intro x member
    obtain ⟨y, link, other⟩ := chain x member
    unfold instances at link
    split at link
    · rename_i sameClass
      split at link
      · rename_i a b hx hy
        refine Or.inr ⟨y, other, beq_iff_eq.mp sameClass, ?_⟩
        simp only [decide_eq_true_eq] at link
        simp [level, hx, hy, link, b.isLt]
      · contradiction
    · exact Or.inl ⟨classOf y, link, y, other, rfl⟩
  have exits : ∀ fuel x, level x + fuel ≥ bound → held x →
      ∃ c, allows (classOf x) c = true ∧ busy c := by
    intro fuel
    induction fuel with
    | zero =>
      intro x enough member
      apply (next x member).resolve_right
      rintro ⟨_, _, _, increases, bounded⟩
      omega
    | succ fuel ih =>
      intro x enough member
      rcases next x member with leaves | ⟨y, other, sameClass, increases, _⟩
      · exact leaves
      · rw [sameClass]
        exact ih y (by omega) other
  have empty := ordered busy (by
    rintro c ⟨x, member, rfl⟩
    exact exits bound x (by omega) member)
  exact fun x member => empty (classOf x) ⟨x, member, rfl⟩

theorem instance_deadlock_free {allows : Nat → Nat → Bool} (ordered : NoChain allows)
    {bound : Nat} {classOf : Nat → Nat} {rank : Nat → Option (Fin bound)}
    (checked : checkEdges (instances allows classOf rank) program = true)
    (path : Reaches program state) (group : Fin n → Prop)
    (closed : ∀ worker, group worker → Blocked state group worker) :
    ∀ worker, ¬ group worker :=
  from_kernel checked (instance_ordered ordered classOf rank) path group closed

private def sampleRank : Nat → Option (Fin 3)
  | 0 => some 1
  | 1 => some 2
  | _ => none

example : instances (fun _ _ => false) (fun _ => 1) sampleRank 0 1 = true := by decide
example : instances (fun _ _ => false) (fun _ => 1) sampleRank 1 0 = false := by decide
example : instances (fun _ _ => false) (fun _ => 1) sampleRank 1 1 = false := by decide
example : instances (fun _ _ => false) (fun _ => 1) sampleRank 0 2 = false := by decide
example : instances (fun _ _ => false) id sampleRank 0 1 = false := by decide

-- The second acquisition can only occur on the successful attempt path.
-- The failure path acquires no guard and needs no outgoing edge.
private def probe : Fin 3 → Code := fun _ =>
  .attempt 1 (.acquire 0 (.release 0 (.release 1 .done))) .done

example : rustCheck [⟨1, 0, []⟩] [2, 3] probe = true := by decide
example : rustCheck [] [2, 3] probe = false := by decide
example : rustCheck [⟨1, 0, [1]⟩] [2, 3] probe = false := by decide
example : compactCheck 2 [(1, 0)] (fun _ => 0) probe = true := by decide
example : compactCheck 1 [(1, 0)] (fun _ => 0) probe = false := by decide
example : compactCheck 2 [] (fun _ => 0) probe = false := by decide
example : compactCheck 2 [(1, 0)] (fun i => if i = 1 then 1 else 0) probe = false := by decide

end Omega.Synchronization.Workers

#print axioms Omega.Synchronization.Workers.rust_deadlock_free
#print axioms Omega.Synchronization.Workers.compact_deadlock_free
#print axioms Omega.Synchronization.Workers.rust_ordered
#print axioms Omega.Synchronization.Workers.compact_ordered
#print axioms Omega.Synchronization.Workers.publication_ordered
#print axioms Omega.Synchronization.Workers.instance_ordered
#print axioms Omega.Synchronization.Workers.instance_deadlock_free
