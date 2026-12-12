import Order

namespace Omega.Synchronization.Interrupt

abbrev Mask := BitVec 16

-- An observation records the locks the thread may hold while interrupts
-- are enabled. This includes unmasking partway through a critical section.
structure Summary where
  handler : Mask
  thread : Mask

def disjoint (s : Summary) : Bool := (s.handler &&& s.thread) == 0

-- Include every possible interrupt acquisition in each exposed row.
-- This can close a cycle even if the two masks are disjoint.
def row (s : Summary) (direct bit : Mask) :=
  if (s.thread &&& bit) != 0 then direct ||| s.handler else direct

def augment (g : Order.Graph) (s : Summary) : Order.Graph where
  rank := g.rank
  edges
    | 0 => g.edges 0
    | i + 1 => row s (g.edges (i + 1)) (Order.bit (i + 1))

def expose (previous held : Mask) := previous ||| held

inductive Observation where
  | handler (bit : Mask)
  | unmasked (held : Mask)

def record (s : Summary) : Observation → Summary
  | .handler bit => {s with handler := s.handler ||| bit}
  | .unmasked held => {s with thread := expose s.thread held}

def Has (event : Observation) (s : Summary) : Prop :=
  match event with
  | .handler bit => s.handler ||| bit = s.handler
  | .unmasked held => s.thread ||| held = s.thread

private theorem kept (e next : Observation) (s : Summary) (prior : Has e s ∨ e = next) :
    Has e (record s next) := by
  cases e <;> cases next <;> simp only [Has, record, expose] at prior ⊢
  all_goals
    rcases prior with known | same
    · first
      | exact known
      | apply BitVec.eq_of_getLsbD_eq
        intro i _
        have bit := congrArg (fun mask : Mask => mask.getLsbD i) known
        simp only [BitVec.getLsbD_or] at bit ⊢
        grind
    · cases same <;> simp [BitVec.or_assoc]

theorem collected {s : Summary} {event : Observation} {events : List Observation}
    (member : event ∈ events) : Has event (events.foldl record s) := by
  suffices ∀ previous, Has event previous ∨ event ∈ events →
      Has event (events.foldl record previous) from this s (.inr member)
  clear member
  induction events with
  | nil => simp
  | cons next rest ih =>
    intro previous possible
    rw [List.foldl_cons]
    apply ih
    rw [List.mem_cons] at possible
    exact (or_assoc.mpr possible).imp_left (kept event next previous)

theorem no_conflict {s : Summary} (safe : disjoint s = true)
    {requested held : Mask} (handler : Has (.handler requested) s)
    (exposure : Has (.unmasked held) s) : requested &&& held = 0 := by
  simp only [disjoint, Has, beq_iff_eq] at safe handler exposure
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  let read := fun mask : Mask => mask.getLsbD i
  have noOverlap := congrArg read safe
  have interrupt := congrArg read handler
  have thread := congrArg read exposure
  simp only [read, BitVec.getLsbD_or, BitVec.getLsbD_and] at noOverlap interrupt thread ⊢
  grind

theorem preemption_descends {g : Order.Graph} {s : Summary}
    (ordered : Order.closed (augment g s) = true)
    {x y : Nat} (x1 : 0 < x) (x15 : x ≤ 15) (y1 : 0 < y) (y15 : y ≤ 15)
    (exposure : s.thread &&& Order.bit x ≠ 0)
    (request : s.handler &&& Order.bit y ≠ 0) :
    (g.rank y).toNat < (g.rank x).toNat := by
  apply Order.strict_descent ordered (x := x) (y := y)
  simp only [Order.indexed, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  refine ⟨⟨⟨⟨x1, x15⟩, y1⟩, y15⟩, ?_⟩
  cases x with
  | zero => exact False.elim (Nat.not_lt_zero _ x1)
  | succ x =>
    simp only [augment, row, bne_iff_ne, ite_eq_left exposure]
    intro empty
    apply request
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have atBit := congrArg (fun m : Mask => m.getLsbD i) empty
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and] at atBit ⊢
    grind

private def ordinary : Order.Graph where
  edges i := if i = 1 then 32768 else 0
  rank i := if i = 1 then 32776 else if i = 15 then 8 else 0

example : Order.closed (augment ordinary ⟨8, 32768⟩) = true := by decide
example : disjoint ⟨2, 32768⟩ = true := by decide
example : Order.closed (augment ordinary ⟨2, 32768⟩) = false := by decide
example : disjoint ([Observation.handler 32768, .unmasked 2].foldl record ⟨0, 0⟩) = true := by decide
example : disjoint ([Observation.unmasked 32770, .handler 32768].foldl record ⟨0, 0⟩) = false := by decide
example : disjoint ([Observation.handler 32768, .unmasked 32770, .unmasked 0].foldl record ⟨0, 0⟩) = false := by decide

end Omega.Synchronization.Interrupt
#print axioms Omega.Synchronization.Interrupt.collected
#print axioms Omega.Synchronization.Interrupt.no_conflict
#print axioms Omega.Synchronization.Interrupt.preemption_descends
