import Deadlock
import Capacity

namespace Omega.Synchronization.Composition

-- The list of alternatives is disjunctive. Each alternative requires every
-- named prerequisite and enough capacity at each of its requests.
structure Alternative (Action : Type) where
  prerequisites : List Action
  requests : List Capacity.Request

structure Protocol (Action : Type) where
  actions : List Action
  choices : Action → List (Alternative Action)
  capacity : Nat → Nat

structure Certificate (Action : Type) where
  order : Action → Nat
  settlement : Nat → Nat

variable {Action : Type}

def prerequisites (protocol : Protocol Action) (action : Action) :=
  (protocol.choices action).map Alternative.prerequisites

def requests (protocol : Protocol Action) :=
  protocol.actions.flatMap fun action =>
    (protocol.choices action).flatMap Alternative.requests

def check (protocol : Protocol Action) (certificate : Certificate Action) : Bool :=
  checkRanks protocol.actions (prerequisites protocol) certificate.order &&
  Capacity.check protocol.capacity certificate.settlement (requests protocol)

-- A shortage is witnessed by actual peer stops from the request's table.
-- Peers at exit still retain their permits. A peer omitted on account of
-- waiting on another pool must itself be blocked on that pool.
def Shortage (protocol : Protocol Action) (blockedPool : Nat → Prop)
    (req : Capacity.Request) : Prop :=
  ∃ total, Capacity.Parked blockedPool req.peers total ∧
    protocol.capacity req.pool < req.own + req.need + total

-- A closed set may mix signal waits, lock acquisition, and capacity waits.
-- Each alternative must have an unavailable prerequisite or a shortage.
structure Blocked (protocol : Protocol Action) (stuck : Action → Prop)
    (blockedPool : Nat → Prop) : Prop where
  covered : ∀ action, stuck action → action ∈ protocol.actions
  shortage : ∀ pool, blockedPool pool →
    ∃ req ∈ requests protocol, req.pool = pool ∧ Shortage protocol blockedPool req
  closed : ∀ action, stuck action → ∀ alt ∈ protocol.choices action,
    (∃ dep ∈ alt.prerequisites, stuck dep) ∨
    (∃ req ∈ alt.requests, Shortage protocol blockedPool req)

theorem no_partial_deadlock {protocol : Protocol Action} {certificate : Certificate Action}
    (accepted : check protocol certificate = true)
    {stuck : Action → Prop} {blockedPool : Nat → Prop}
    (group : Blocked protocol stuck blockedPool) :
    (∀ action, ¬ stuck action) ∧ (∀ pool, ¬ blockedPool pool) := by
  obtain ⟨ordered, fits⟩ := Bool.and_eq_true _ _ |>.mp accepted
  have covers : Capacity.Covers protocol.capacity (requests protocol) blockedPool := by
    intro pool blocked
    obtain ⟨request, valid, rfl, shortage⟩ := group.shortage pool blocked
    exact ⟨request, valid, rfl, shortage⟩
  have free := Capacity.no_blocked_pool fits covers
  refine ⟨ranks_exclude_partial_deadlock ordered group.covered ?_, free⟩
  intro action stuckAction alternative member
  obtain ⟨alt, available, rfl⟩ := List.mem_map.mp member
  rcases group.closed action stuckAction alt available with dependency | shortage
  · exact dependency
  obtain ⟨request, belongs, total, parked, short⟩ := shortage
  have included : request ∈ requests protocol := by
    exact List.mem_flatMap.mpr ⟨action, group.covered action stuckAction,
      List.mem_flatMap.mpr ⟨alt, available, belongs⟩⟩
  have bound := Capacity.retention_bound (rank := certificate.settlement)
    (pool := request.pool) parked (fun other _ => free other)
  simp only [Capacity.check, List.all_eq_true, decide_eq_true_eq] at fits
  exact False.elim (Nat.not_lt_of_ge
    (Nat.le_trans (Nat.add_le_add_left bound _) (fits request included)) short)

-- Two workers need one slot each. Each may retain one at exit. Removing
-- the second slot invalidates the certificate despite the signal ordering.
private def pair (slots : Nat) : Protocol Nat where
  actions := [0, 1]
  choices := fun action =>
    [⟨if action == 0 then [] else [0], [⟨0, 0, 1, [[⟨1, none⟩]]⟩]⟩]
  capacity := fun _ => slots

example : check (pair 2) ⟨id, id⟩ = true := by decide
example : check (pair 1) ⟨id, id⟩ = false := by decide
example : check (pair 2) ⟨fun _ => 0, id⟩ = false := by decide

end Omega.Synchronization.Composition

#print axioms Omega.Synchronization.Composition.no_partial_deadlock
