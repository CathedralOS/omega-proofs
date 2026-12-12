/- Check one bit of the self-hosted signal analysis at a time.
   A program point is the position immediately before an instruction.
   Edges can include back edges. Paths can visit the same point arbitrarily
   many times. Runtime paths are a subset of the paths allowed here. -/
namespace Omega.Synchronization.Signals

structure Graph (Point : Type) where
  entry : Point
  next : Point → List Point
  completes : Point → Bool
  waits : Point → Bool

variable {Point : Type}

-- Concrete progress of the chosen signal. Even infeasible branches and
-- blocked waits may be traversed. Other workers' publications can only help.
inductive Reaches (graph : Graph Point) : Point → Bool → Prop
  | entry (initial : Bool) : Reaches graph graph.entry initial
  | step {before after : Point} {ready : Bool}
      (path : Reaches graph before ready)
      (edge : after ∈ graph.next before) (external : Bool) :
      Reaches graph after (ready || graph.completes before || external)

-- At a stable pass, every outgoing missing bit is included at the
-- destination. A publication clears it before propagation. On an
-- unreachable point the proposed missing bit can be false.
def check [DecidableEq Point] (graph : Graph Point) (points : List Point)
    (missing : Point → Bool) : Bool :=
  points.contains graph.entry && missing graph.entry &&
  points.all fun point =>
    !missing point ||
      (!graph.waits point &&
        (graph.completes point ||
          (graph.next point).all fun successor => points.contains successor && missing successor))

theorem missing_invariant [DecidableEq Point] {graph : Graph Point}
    {points : List Point} {missing : Point → Bool}
    (accepted : check graph points missing = true)
    {point : Point} {ready : Bool} (path : Reaches graph point ready)
    (absent : ready = false) : point ∈ points ∧ missing point = true := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, List.all_eq_true] at accepted
  induction path with
  | entry => exact accepted.1
  | @step before after ready path edge external ih =>
    simp only [Bool.or_eq_false_iff] at absent
    obtain ⟨member, possible⟩ := ih absent.1.1
    rcases accepted.2 before member with impossible | ⟨_, published | propagated⟩
    · simp [possible] at impossible
    · simp [published] at absent
    · exact propagated after edge

theorem every_reachable_wait_ready [DecidableEq Point] {graph : Graph Point}
    {points : List Point} {missing : Point → Bool}
    (accepted : check graph points missing = true)
    {point : Point} {ready : Bool} (path : Reaches graph point ready)
    (waiting : graph.waits point = true) : ready = true := by
  cases ready with
  | true => rfl
  | false =>
    obtain ⟨member, possible⟩ := missing_invariant accepted path rfl
    simp only [check, Bool.and_eq_true, List.all_eq_true] at accepted
    have atWait := accepted.2 point member
    simp [possible, waiting] at atWait

-- The later predecessor can reach the join without completing.
private def diamond (both : Bool) : Graph Nat where
  entry := 0
  next := fun point => match point with
    | 0 => [1, 3]
    | 1 | 3 => [2]
    | _ => []
  completes := fun point => point == 1 || (both && point == 3)
  waits := fun point => point == 2

example : check (diamond true) [0,1,2,3] (fun point => point != 2) = true := by decide
example : check (diamond false) [0,1,2,3] (fun point => point != 2) = false := by decide
example : check (diamond false) [0,1,2,3] (fun _ => true) = false := by decide

end Omega.Synchronization.Signals

#print axioms Omega.Synchronization.Signals.missing_invariant
#print axioms Omega.Synchronization.Signals.every_reachable_wait_ready
