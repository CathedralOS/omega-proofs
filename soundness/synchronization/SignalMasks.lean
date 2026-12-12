import SignalPaths

namespace Omega.Synchronization.Signals

abbrev Mask := BitVec 16

def transfer (missing completed : Mask) := missing &&& ~~~completed
def join (previous incoming : Mask) := previous ||| incoming
def pending (missing waitMask : Mask) := missing &&& waitMask

structure Rows (Point : Type) where
  entry : Point
  next : Point → List Point
  completed : Point → Mask
  waits : Point → Mask
  missing : Point → Mask

variable {Point : Type}

def bitGraph (rows : Rows Point) (bit : Nat) : Graph Point where
  entry := rows.entry
  next := rows.next
  completes := fun point => (rows.completed point).getLsbD bit
  waits := fun point => (rows.waits point).getLsbD bit

-- At the end of a stable pass, adding any live predecessor's output
-- to its successor must leave the missing-signal mask unchanged.
def stable [DecidableEq Point] (rows : Rows Point) (points : List Point) : Bool :=
  points.contains rows.entry && rows.missing rows.entry == 65534 &&
    points.all fun point =>
      pending (rows.missing point) (rows.waits point) == 0 &&
      (rows.next point).all fun successor =>
        points.contains successor &&
          join (rows.missing successor) (transfer (rows.missing point) (rows.completed point))
            == rows.missing successor

private theorem initial_bit (bit : Nat) (positive : 0 < bit) (valid : bit < 16) :
    (65534 : Mask).getLsbD bit = true := by
  have mask : (65534 : Mask) = ~~~(1#16) := by decide
  rw [mask, BitVec.getLsbD_not, BitVec.getLsbD_one]
  simp [valid, Nat.ne_of_gt positive]

theorem stable_wait_ready [DecidableEq Point] {rows : Rows Point} {points : List Point}
    (accepted : stable rows points = true)
    {bit : Nat} (positive : 0 < bit) (valid : bit < 16) {point : Point} {ready : Bool}
    (path : Reaches (bitGraph rows bit) point ready)
    (waiting : (rows.waits point).getLsbD bit = true) : ready = true := by
  apply every_reachable_wait_ready (missing := fun p => (rows.missing p).getLsbD bit)
    (points := points) _ path waiting
  simp only [stable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at accepted
  simp only [check, bitGraph, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true]
  refine ⟨⟨accepted.1.1, ?_⟩, ?_⟩
  · rw [accepted.1.2]
    exact initial_bit bit positive valid
  intro source member
  by_cases missing : (rows.missing source).getLsbD bit = true
  · right
    obtain ⟨noWait, outgoing⟩ := accepted.2 source member
    constructor
    · have observed := congrArg (fun value : Mask => value.getLsbD bit) noWait
      simp [pending, BitVec.getLsbD_and, missing] at observed
      simp [observed]
    · by_cases complete : (rows.completed source).getLsbD bit = true
      · exact Or.inl complete
      right
      intro successor edge
      obtain ⟨present, unchanged⟩ := outgoing successor edge
      have observed := congrArg (fun value : Mask => value.getLsbD bit) unchanged
      simp only [join, transfer, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        decide_eq_true valid, missing] at observed
      simp [complete] at observed
      exact ⟨present, observed⟩
  · left
    simp [missing]

end Omega.Synchronization.Signals

#print axioms Omega.Synchronization.Signals.stable_wait_ready
