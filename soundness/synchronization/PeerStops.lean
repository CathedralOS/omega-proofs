import Capacity

namespace Omega.Synchronization.Capacity

-- Events for one peer, relative to an outstanding request on pool p.
-- "guaranteed" is independent of contested capacity. "possible" includes
-- all publishers other than the owner's suffix starting at the request.
structure Signals where
  guaranteed : Nat → Bool
  possible : Nat → Bool

inductive Event where
  | take (pool count : Nat)
  | give (pool count : Nat)
  | wait (signal : Nat)
  | alternative (signals : List Nat) (timeout : Option Nat)
  | publish (signal : Nat)
  | opaque

def balance (pool held : Nat) : Event → Nat
  | .take target count => if pool = target then held + count else held
  | .give target count => if pool = target then held - count else held
  | _ => held

-- Only a mandatory signal with no possible earlier publication cuts
-- off the suffix. In particular an alternative timeout can bypass it.
def canPass (signals : Signals) : Event → Bool
  | .wait signal => signals.guaranteed signal || signals.possible signal
  | _ => true

def pause (signals : Signals) (held : Nat) : Event → Option Stop
  | .take target count => if count = 0 then none else some ⟨held, some target⟩
  | .wait signal => if signals.guaranteed signal then none else some ⟨held, none⟩
  | .alternative choices timeout =>
    if choices.any signals.guaranteed then none else some ⟨held, timeout⟩
  | .opaque => some ⟨held, none⟩
  | _ => none

def stops (signals : Signals) (pool held : Nat) : List Event → List Stop
  | [] => [⟨held, none⟩]
  | event :: rest =>
    (pause signals held event).toList ++
      if canPass signals event then stops signals pool (balance pool held event) rest else []

-- Read the retained count at the actual program counter. The next event
-- can be blocked even if it can also be passed in another execution.
inductive AtStop (signals : Signals) (pool : Nat) (blocked : Nat → Prop) :
    Nat → List Event → Nat → Prop
  | exit (held) : AtStop signals pool blocked held [] held
  | acquire {held target count rest} (positive : count ≠ 0) (busy : blocked target) :
    AtStop signals pool blocked held (.take target count :: rest) held
  | wait {held signal rest} (absent : signals.guaranteed signal = false) :
    AtStop signals pool blocked held (.wait signal :: rest) held
  | alternative {held choices timeout rest} (absent : choices.any signals.guaranteed = false)
      (busy : ∀ target, timeout = some target → blocked target) :
    AtStop signals pool blocked held (.alternative choices timeout :: rest) held
  | opaque {held rest} : AtStop signals pool blocked held (.opaque :: rest) held
  | step {held event rest retained} (possible : canPass signals event = true)
      (next : AtStop signals pool blocked (balance pool held event) rest retained) :
    AtStop signals pool blocked held (event :: rest) retained

variable {signals : Signals} {pool : Nat} {blocked : Nat → Prop}

theorem stop_covered {held code retained}
    (actual : AtStop signals pool blocked held code retained) :
    ∃ dependency, Stop.mk retained dependency ∈ stops signals pool held code ∧
      ∀ target, dependency = some target → blocked target := by
  induction actual with
  | exit => exact ⟨none, by simp [stops], by simp⟩
  | @acquire held target count rest positive busy =>
    exact ⟨some target, by simp [stops, pause, positive], by simpa using busy⟩
  | wait absent => exact ⟨none, by simp [stops, pause, absent], by simp⟩
  | alternative absent busy => exact ⟨_, by simp [stops, pause, absent], busy⟩
  | «opaque» => exact ⟨none, by simp [stops, pause], by simp⟩
  | step possible _ ih =>
    obtain ⟨dependency, later, busy⟩ := ih
    exact ⟨dependency, by simp [stops, possible, later], busy⟩

inductive AllStopped (signals : Signals) (pool : Nat) (blocked : Nat → Prop) :
    List (List Event) → Nat → Prop
  | nil : AllStopped signals pool blocked [] 0
  | cons {code rest count total} (peer : AtStop signals pool blocked 0 code count)
      (others : AllStopped signals pool blocked rest total) :
    AllStopped signals pool blocked (code :: rest) (count + total)

theorem peers_covered {peers total} (actual : AllStopped signals pool blocked peers total) :
    Parked blocked (peers.map (stops signals pool 0)) total := by
  induction actual with
  | nil => exact .nil
  | cons peer _ ih =>
    obtain ⟨dependency, member, waiting⟩ := stop_covered peer
    exact .cons ⟨_, dependency⟩ member waiting ih

theorem peak_bounds_execution {peers total} {rank : Nat → Nat}
    (actual : AllStopped signals pool blocked peers total)
    (settled : ∀ other, rank other < rank pool → ¬ blocked other) :
    total ≤ bound rank pool (peers.map (stops signals pool 0)) :=
  retention_bound (peers_covered actual) settled

-- The compilers do not allocate the stop tables. They keep only the
-- largest charge seen so far while scanning each peer from left to right.
def scan (signals : Signals) (rank : Nat → Nat) (pool held high : Nat) :
    List Event → Nat
  | [] => max high held
  | event :: rest =>
    let next := match pause signals held event with
      | none => high
      | some stop => max high (charge rank pool stop)
    if canPass signals event then scan signals rank pool (balance pool held event) next rest
    else max high held

theorem scan_exact (signals : Signals) (rank : Nat → Nat) (pool held high : Nat)
    (code : List Event) :
    scan signals rank pool held high code = max high (peak rank pool (stops signals pool held code)) := by
  induction code generalizing held high with
  | nil => simp [scan, stops, peak, charge]
  | cons event rest ih =>
    by_cases possible : canPass signals event = true
    · simp only [scan, stops, possible, ite_true, ih]
      cases pause signals held event <;> simp [peak, Nat.max_assoc]
    · cases event <;> simp [canPass] at possible
      simp [scan, stops, canPass, possible, pause, peak, charge]

end Omega.Synchronization.Capacity

#print axioms Omega.Synchronization.Capacity.stop_covered
#print axioms Omega.Synchronization.Capacity.peers_covered
#print axioms Omega.Synchronization.Capacity.peak_bounds_execution

#print axioms Omega.Synchronization.Capacity.scan_exact
