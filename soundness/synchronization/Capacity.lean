/- Finite-capacity proof rule. A successful interleaving alone says nothing
   about a different interleaving's retained permits. Charge every peer's
   worst possible retention once, including at exit. A stop can be omitted
   only if the pool on which it blocks was settled strictly earlier. -/
namespace Omega.Synchronization.Capacity

structure Stop where
  retained : Nat
  waitsOn : Option Nat -- pool ID, absent for exit or a signal wait

structure Request where
  pool : Nat
  own : Nat
  need : Nat
  peers : List (List Stop)

def charge (rank : Nat → Nat) (pool : Nat) (stop : Stop) : Nat :=
  match stop.waitsOn with
  | none => stop.retained
  | some other => if rank other < rank pool then 0 else stop.retained

def peak (rank : Nat → Nat) (pool : Nat) : List Stop → Nat
  | [] => 0
  | stop :: rest => max (charge rank pool stop) (peak rank pool rest)

def bound (rank : Nat → Nat) (pool : Nat) : List (List Stop) → Nat
  | [] => 0
  | peer :: rest => peak rank pool peer + bound rank pool rest

def check (capacity rank : Nat → Nat) (requests : List Request) : Bool :=
  requests.all fun req =>
    decide (req.own + req.need + bound rank req.pool req.peers ≤ capacity req.pool)

-- A possible simultaneous parking configuration, choosing one stop per
-- peer. We do not assume independence or require every combination to occur.
inductive Parked (blocked : Nat → Prop) : List (List Stop) → Nat → Prop
  | nil : Parked blocked [] 0
  | cons {stops peers total} (stop : Stop) (member : stop ∈ stops)
      (waiting : ∀ other, stop.waitsOn = some other → blocked other)
      (rest : Parked blocked peers total) :
      Parked blocked (stops :: peers) (stop.retained + total)

variable {rank capacity : Nat → Nat} {pool : Nat} {blocked : Nat → Prop}

private theorem charged_le_peak {stops : List Stop} {stop : Stop}
    (member : stop ∈ stops) : charge rank pool stop ≤ peak rank pool stops := by
  induction stops with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with equal | later
    · subst head
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

theorem retention_bound {peers : List (List Stop)} {total : Nat}
    (parked : Parked blocked peers total)
    (earlier : ∀ other, rank other < rank pool → ¬ blocked other) :
    total ≤ bound rank pool peers := by
  induction parked with
  | nil => exact Nat.le_refl 0
  | cons stop member waiting _ ih =>
    have paid : charge rank pool stop = stop.retained := by
      unfold charge
      cases h : stop.waitsOn with
      | none => rfl
      | some other =>
        exact ite_eq_right fun smaller => earlier other smaller (waiting other h)
    apply Nat.add_le_add _ ih
    rw [← paid]
    exact charged_le_peak member

-- If a pool is blocked, some actual request at that pool cannot fit
-- after accounting for the other participants' real retained permits.
def Covers (capacity : Nat → Nat) (requests : List Request) (blocked : Nat → Prop) : Prop :=
  ∀ pool, blocked pool → ∃ req ∈ requests, req.pool = pool ∧
    ∃ total, Parked blocked req.peers total ∧ capacity pool < req.own + req.need + total

theorem no_blocked_pool {requests : List Request}
    (accepted : check capacity rank requests = true)
    (covered : Covers capacity requests blocked) : ∀ pool, ¬ blocked pool := by
  simp only [check, List.all_eq_true, decide_eq_true_eq] at accepted
  have exclude : ∀ limit pool, rank pool < limit → ¬ blocked pool := by
    intro limit
    induction limit with
    | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ limit ih =>
      intro pool below stuck
      obtain ⟨req, member, rfl, total, parked, shortage⟩ := covered pool stuck
      have holds := retention_bound (rank := rank) (pool := req.pool) parked
        (fun other lower => ih other (Nat.lt_of_lt_of_le lower (Nat.le_of_lt_succ below)))
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left holds _) (accepted req member)) shortage
  exact fun pool => exclude (rank pool + 1) pool (Nat.lt_succ_self _)

private def request (other : Option Nat) : Request :=
  ⟨1, 0, 1, [[⟨1, other⟩, ⟨0, none⟩]]⟩

example : check (fun _ => 1) id [request (some 0)] = true := by decide
example : check (fun _ => 1) id [request (some 1)] = false := by decide
example : check (fun _ => 1) id [request none] = false := by decide
example : check (fun _ => 2) id [request none] = true := by decide

end Omega.Synchronization.Capacity

#print axioms Omega.Synchronization.Capacity.retention_bound
#print axioms Omega.Synchronization.Capacity.no_blocked_pool
