import WorkerKernels
import Replay
import MaskEvidence

namespace Omega.Synchronization.Holds

-- Conditions are identifiers for complete retry predicates on resolved
-- resources. A typed store can make some of them false and leave others true.
structure Hold where
  resource : Nat
  condition : Nat
  deriving DecidableEq

def before (a b : Hold) : Bool :=
  decide (a.resource < b.resource) ||
    (a.resource == b.resource && decide (a.condition < b.condition))

def same (a b : Hold) : Bool := a.resource == b.resource && a.condition == b.condition

theorem same_exact (a b : Hold) : same a b = true ↔ a = b := by
  cases a; cases b; simp [same]

-- Fuel is output capacity. Exhaustion with live input is a refusal.
-- Soundness of a successful merge does not require a sorting assumption.
def merge : Nat → List Hold → List Hold → Option (List Hold)
  | _, [], [] => some []
  | 0, _, _ => none
  | n+1, a :: xs, [] => (merge n xs []).map (a :: ·)
  | n+1, [], b :: ys => (merge n [] ys).map (b :: ·)
  | n+1, a :: xs, b :: ys =>
    if before a b then (merge n xs (b :: ys)).map (a :: ·)
    else if same a b then (merge n xs ys).map (a :: ·)
    else (merge n (a :: xs) ys).map (b :: ·)

theorem merge_exact {n : Nat} {xs ys out : List Hold} (ok : merge n xs ys = some out)
    (h : Hold) : h ∈ out ↔ h ∈ xs ∨ h ∈ ys := by
  induction n generalizing xs ys out with
  | zero =>
    cases xs <;> cases ys <;> simp [merge] at ok
    simp [← ok]
  | succ n ih =>
    cases xs <;> cases ys <;> simp only [merge] at ok
    · simp [← Option.some.inj ok]
    all_goals repeat' split at ok
    all_goals
      obtain ⟨tail, valid, rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [List.mem_cons, ih valid]
      grind [same_exact]

def keep (test : Option Bool) : Bool := test != some false

def store (target : Nat) (matchesCondition : Nat → Option Bool) (held : List Hold) :=
  held.filter fun h => h.resource != target || keep (matchesCondition h.condition)

theorem store_after_merge {n : Nat} {xs ys out : List Hold}
    (ok : merge n xs ys = some out) (target : Nat) (test : Nat → Option Bool) (h : Hold) :
    h ∈ store target test out ↔ h ∈ store target test xs ∨ h ∈ store target test ys := by
  simp only [store, List.mem_filter, merge_exact ok]
  grind

-- A CFG edge can model an acquisition, an attempt, an exact store or
-- ordinary control flow. The concrete path takes a single outcome. The
-- certificate must include all possible outcomes, including back edges.
inductive Action where
  | take (fact : Hold)
  | attempt (fact : Hold)
  | write (target : Nat) (test : Nat → Option Bool)
  | skip

inductive Step : List Hold → Action → List Hold → Prop where
  | take {held fact} : Step held (.take fact) (fact :: held)
  | success {held fact} : Step held (.attempt fact) (fact :: held)
  | failure {held fact} : Step held (.attempt fact) held
  | write {held target test} : Step held (.write target test) (store target test held)
  | skip {held} : Step held .skip held

def insert (h : Hold) : List Hold → List Hold
  | [] => [h]
  | x :: xs =>
    if before h x then h :: x :: xs
    else if same h x then x :: xs
    else x :: insert h xs

theorem insert_exact (h x : Hold) (xs : List Hold) :
    x ∈ insert h xs ↔ x = h ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    rw [insert]
    split
    · simp
    · split
      · rename_i eq
        rw [same_exact] at eq
        simp [eq]
      · simp only [List.mem_cons, ih]
        grind

def transfer (held : List Hold) : Action → List Hold
  | .take fact | .attempt fact => insert fact held
  | .write target test => store target test held
  | .skip => held

structure Graph where
  points : List Nat
  entry : Nat
  edges : Nat → List (Action × Nat)

inductive Reaches (g : Graph) : Nat → List Hold → Prop where
  | start : Reaches g g.entry []
  | step {src dst held after act} (prev : Reaches g src held)
      (edge : (act, dst) ∈ g.edges src) (runs : Step held act after) : Reaches g dst after

structure Certificate where
  table : Nat → List Hold
  capacity : Nat
  allows : Nat → Nat → Bool

-- Check stability by membership so that neither iteration order nor
-- duplicate entries affect the proof. An incomplete merge cannot settle.
def settled (capacity : Nat) (old incoming : List Hold) : Bool :=
  match merge capacity old incoming with
  | none => false
  | some out => out.all fun fact => old.contains fact

def records (allows : Nat → Nat → Bool) (held : List Hold) : Action → Bool
  | .take requested =>
    held.all fun fact => allows fact.resource requested.resource
  | _ => true

def stable (g : Graph) (cert : Certificate) : Bool :=
  g.points.contains g.entry &&
    g.points.all fun src =>
      (g.edges src).all fun (act, dst) =>
        g.points.contains dst && records cert.allows (cert.table src) act &&
        settled cert.capacity (cert.table dst) (transfer (cert.table src) act)

private theorem included {n old incoming} (ok : settled n old incoming = true) :
    incoming ⊆ old := by
  unfold settled at ok
  cases joined : merge n old incoming with
  | none => simp [joined] at ok
  | some out =>
    rw [joined] at ok
    intro fact member
    exact List.contains_iff_mem.mp (List.all_eq_true.mp ok fact
      ((merge_exact joined fact).mpr (Or.inr member)))

private theorem step_covered {actual table act after} (prior : actual ⊆ table)
    (step : Step actual act after) : after ⊆ transfer table act := by
  intro fact present
  cases step <;> simp only [transfer, store, List.mem_filter, List.mem_cons, insert_exact] at present ⊢
  all_goals grind

theorem path_covered {g cert} (accepted : stable g cert = true)
    {point held} (path : Reaches g point held) :
    point ∈ g.points ∧ held ⊆ cert.table point := by
  simp only [stable, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at accepted
  induction path with
  | start => exact ⟨accepted.1, List.nil_subset _⟩
  | @step src dst held after act _ member runs ih =>
    obtain ⟨⟨valid, _⟩, joined⟩ := accepted.2 src ih.1 (act, dst) member
    exact ⟨valid, List.Subset.trans (step_covered ih.2 runs) (included joined)⟩

private theorem dependency {g cert point held request dst}
    (accepted : stable g cert = true) (path : Reaches g point held)
    (edge : (Action.take request, dst) ∈ g.edges point) :
    ∀ fact ∈ held, cert.allows fact.resource request.resource = true := by
  obtain ⟨valid, covered⟩ := path_covered accepted path
  simp only [stable, Bool.and_eq_true, List.all_eq_true] at accepted
  have seen := (accepted.2 point valid (.take request, dst) edge).1.2
  simp only [records, List.all_eq_true] at seen
  exact fun fact owns => seen fact (covered owns)

private theorem exclude {allows} (ordered : Workers.NoChain allows)
    {Worker : Type} (held : Worker → List Hold) (group : Worker → Prop)
    (waits : ∀ w, group w → ∃ owner, group owner ∧ ∃ other ∈ held owner,
      ∀ fact ∈ held w, allows fact.resource other.resource = true) :
    ∀ w, ¬ group w := by
  let busy := fun resource => ∃ w, group w ∧ ∃ fact ∈ held w, fact.resource = resource
  have free : ∀ resource, ¬ busy resource := by
    apply ordered busy
    rintro resource ⟨w, member, fact, owns, rfl⟩
    obtain ⟨owner, stuck, other, holds, links⟩ := waits w member
    exact ⟨other.resource, links fact owns, owner, stuck, other, holds, rfl⟩
  intro w member
  obtain ⟨owner, stuck, fact, owns, _⟩ := waits w member
  exact free fact.resource ⟨owner, stuck, fact, owns, rfl⟩

-- Each blocked worker has a reachable prefix and a pending acquisition
-- whose exact resource is held by another member (possibly itself).
-- Prefixes need not be co-schedulable. This overapproximation is safe.
theorem no_closed_wait {g cert} (accepted : stable g cert = true)
    (ordered : Workers.NoChain cert.allows)
    {Worker : Type} (point : Worker → Nat) (held : Worker → List Hold)
    (group : Worker → Prop)
    (paths : ∀ w, group w → Reaches g (point w) (held w))
    (waits : ∀ w, group w → ∃ request dst owner fact,
      (Action.take request, dst) ∈ g.edges (point w) ∧ group owner ∧
      fact ∈ held owner ∧ request.resource = fact.resource) :
    ∀ w, ¬ group w := by
  apply exclude ordered held group
  intro w member
  obtain ⟨request, dst, owner, other, edge, stuck, holds, sameCell⟩ := waits w member
  refine ⟨owner, stuck, other, holds, ?_⟩
  rw [← sameCell]
  exact dependency accepted (paths w member) edge

-- An interrupted worker need not have an acquisition in its own code.
-- It cannot release its guards until the handler's request succeeds.
def Interrupted (irq : Interrupt.Summary) (held : List Hold) (request : Nat) : Prop :=
  0 < request ∧ request ≤ 15 ∧ irq.handler &&& Order.bit request ≠ 0 ∧
    ∀ fact ∈ held, 0 < fact.resource ∧ fact.resource ≤ 15 ∧
      irq.thread &&& Order.bit fact.resource ≠ 0

theorem published_mixed {graph irq ok retained pending active root checkedRoot id checkedId matchesBody matchesLocal}
    (published : Replay.publishable graph irq ok retained pending active root checkedRoot id checkedId
      matchesBody matchesLocal = true)
    {g cert} (accepted : stable g cert = true)
    (sameGraph : cert.allows = Order.indexed (Interrupt.augment graph irq))
    {Worker : Type} (point : Worker → Nat) (held : Worker → List Hold)
    (group : Worker → Prop)
    (paths : ∀ w, group w → Reaches g (point w) (held w))
    (waits : ∀ w, group w → ∃ owner, group owner ∧ ∃ other ∈ held owner,
      (∃ request dst, (Action.take request, dst) ∈ g.edges (point w) ∧
        request.resource = other.resource) ∨ Interrupted irq (held w) other.resource) :
    ∀ w, ¬ group w := by
  simp only [Replay.publishable, Bool.and_eq_true] at published
  have ordered := published.1.1.2
  let rank := fun x => (graph.rank x).toNat
  have descends : Workers.NoChain (Workers.descending rank) :=
    Workers.ranked rank (fun link => of_decide_eq_true link)
  apply exclude descends held group
  intro w member
  obtain ⟨owner, stuck, other, holds, waiting⟩ := waits w member
  refine ⟨owner, stuck, other, holds, ?_⟩
  intro fact owns
  apply decide_eq_true
  rcases waiting with ⟨request, dst, edge, same⟩ | ⟨y1, y15, handler, exposed⟩
  · have recorded := dependency accepted (paths w member) edge fact owns
    rw [sameGraph, same] at recorded
    exact Order.strict_descent ordered recorded
  · obtain ⟨x1, x15, visible⟩ := exposed fact owns
    exact Interrupt.preemption_descends ordered x1 x15 y1 y15 visible handler

-- The conservative self-hosted rule scans every acquisition site, including
-- nonblocking attempts. Even a different mask claim at every site cannot
-- remove an actual hold from the combined summary.
def acquisitions (g : Graph) (claim : Nat → Hold → Nat) : List MaskEvidence.Acquisition :=
  g.points.flatMap fun src =>
    (g.edges src).filterMap fun (act, _) =>
      match act with
      | .take fact | .attempt fact => some (claim src fact, Order.bit fact.resource)
      | _ => none

theorem held_acquired {g cert} (accepted : stable g cert = true)
    (claim : Nat → Hold → Nat) {point held} (path : Reaches g point held) :
    ∀ fact ∈ held, ∃ flag, (flag, Order.bit fact.resource) ∈ acquisitions g claim := by
  induction path with
  | start => simp
  | @step src dst prev after act prior edge runs ih =>
    have listed := (path_covered accepted prior).1
    intro fact owns
    cases runs with
    | take | success =>
      rcases List.mem_cons.mp owns with rfl | earlier
      · exact ⟨_, List.mem_flatMap.mpr ⟨src, listed,
          List.mem_filterMap.mpr ⟨_, edge, rfl⟩⟩⟩
      · exact ih fact earlier
    | write => exact ih fact (List.mem_filter.mp owns).1
    | failure | skip => exact ih fact owns

def scanned (g : Graph) (handler : Interrupt.Mask) (initial : MaskEvidence.Exposures)
    (claim : Nat → Hold → Nat) :=
  MaskEvidence.summary handler (MaskEvidence.scan initial (acquisitions g claim))

-- No premise about the exposure of a suspended worker is needed here.
-- The owner of a lock requested by a handler must itself have acquired it.
theorem published_scan {graph g handler initial claim ok retained pending active root checkedRoot id
    checkedId matchesBody matchesLocal}
    (published : Replay.publishable graph (scanned g handler initial claim)
      ok retained pending active root checkedRoot id checkedId matchesBody matchesLocal = true)
    {cert} (accepted : stable g cert = true)
    (sameGraph : cert.allows = Order.indexed
      (Interrupt.augment graph (scanned g handler initial claim)))
    {Worker : Type} (point : Worker → Nat) (held : Worker → List Hold)
    (group : Worker → Prop)
    (paths : ∀ w, group w → Reaches g (point w) (held w))
    (waits : ∀ w, group w → ∃ owner, group owner ∧ ∃ other ∈ held owner,
      (∃ request dst, (Action.take request, dst) ∈ g.edges (point w) ∧
        request.resource = other.resource) ∨ handler &&& Order.bit other.resource ≠ 0) :
    ∀ w, ¬ group w := by
  simp only [Replay.publishable, Bool.and_eq_true] at published
  have ordered : Workers.NoChain cert.allows := by
    rw [sameGraph]
    exact Workers.publication_ordered published.1.1.2
  apply no_closed_wait accepted ordered point held group paths
  intro w member
  obtain ⟨owner, stuck, other, holds, waiting⟩ := waits w member
  rcases waiting with ⟨request, dst, edge, same⟩ | interrupt
  · exact ⟨request, dst, owner, other, edge, stuck, holds, same⟩
  · obtain ⟨_, observed⟩ := held_acquired accepted claim (paths owner stuck) other holds
    exact False.elim (interrupt (MaskEvidence.no_mask_assumption published.1.2 observed))

private def a : Hold := ⟨1, 0⟩
private def b : Hold := ⟨1, 1⟩
example : settled 2 [a] [b] = false := by decide
example : settled 1 [a] [b] = false := by decide
example : settled 2 [a, b] [a, b] = true := by decide
example : store 1 (fun c => some (c == 1)) [a, b] = [b] := by decide
example : store 1 (fun _ => none) [a, b] = [a, b] := by decide

-- The store releases a, while b can survive an arbitrary number of trips
-- around 1 -> 2 -> 1 and contribute a later 1 -> 2 lock edge.
private def c : Hold := ⟨2, 0⟩
private def loopExample : Graph where
  points := [0, 1, 2, 3]
  entry := 0
  edges
    | 0 => [(.take a, 1), (.take b, 1)]
    | 1 => [(.write 1 (fun i => some (i == 1)), 2)]
    | 2 => [(.skip, 1), (.take c, 3)]
    | _ => []

example : Interrupt.disjoint (scanned loopExample 2 ⟨0, 0⟩ (fun _ _ => 1)) = false := by decide
example : Interrupt.disjoint (scanned loopExample 8 ⟨0, 0⟩ (fun _ _ => 1)) = true := by decide

private def complete : Certificate where
  table
    | 1 => [a, b]
    | 2 => [b]
    | 3 => [b, c]
    | _ => []
  capacity := 2
  allows := Workers.recorded [⟨1, 2, []⟩]

example : stable loopExample complete = true := by decide
example : Workers.NoChain complete.allows :=
  Workers.rust_ordered (edges := [⟨1, 2, []⟩]) (rank := [0, 3, 2]) (by decide)

private def small : Order.Graph where
  edges i := if i = 1 then 4 else 0
  rank i := if i = 1 then 1 else 0

example : stable loopExample {complete with allows := Order.indexed small} = true := by decide
example : Workers.NoChain (Order.indexed small) := Workers.publication_ordered (by decide)
example : stable loopExample {complete with allows := Workers.indexed 3 [(1, 2)]} = true := by decide
example : Workers.NoChain (Workers.indexed 3 [(1, 2)]) :=
  Workers.compact_ordered (aliases := fun _ => 0) (by decide) (by decide)
example : stable loopExample {complete with allows := Workers.indexed 2 [(1, 2)]} = false := by decide
example : stable loopExample {complete with allows := Workers.recorded []} = false := by decide
example : stable loopExample {complete with capacity := 1} = false := by decide
example : stable loopExample {complete with table := (fun i => if i = 1 then [a] else complete.table i)} = false := by decide

end Omega.Synchronization.Holds
#print axioms Omega.Synchronization.Holds.same_exact
#print axioms Omega.Synchronization.Holds.merge_exact
#print axioms Omega.Synchronization.Holds.store_after_merge
#print axioms Omega.Synchronization.Holds.path_covered
#print axioms Omega.Synchronization.Holds.no_closed_wait
#print axioms Omega.Synchronization.Holds.insert_exact
#print axioms Omega.Synchronization.Holds.published_mixed
#print axioms Omega.Synchronization.Holds.held_acquired
#print axioms Omega.Synchronization.Holds.published_scan
