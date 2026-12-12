namespace Omega.Synchronization.Ownership

abbrev Mask := BitVec 16

def acquire (unowned bit : Mask) := unowned &&& ~~~bit
def release (unowned bit : Mask) := unowned ||| bit
def join (previous incoming : Mask) := previous ||| incoming
def missing (unowned bit : Mask) := unowned &&& bit

-- Split a conditional attempt into two edges. An ignored result
-- requires both concrete outcomes to fit the unchanged absence mask.
inductive Action where
  | acquire (bit : Mask)
  | release (bit : Mask)
  | ignored (bit : Mask)
  | keep

def transfer (unowned : Mask) : Action → Mask
  | .acquire bit => acquire unowned bit
  | .release bit => release unowned bit
  | .ignored _ | .keep => unowned

def needed : Action → Mask
  | .release bit => bit
  | _ => 0

inductive Step (unowned : Mask) : Action → Mask → Prop
  | take (bit) : Step unowned (.acquire bit) (acquire unowned bit)
  | drop (bit) : Step unowned (.release bit) (release unowned bit)
  | success (bit) : Step unowned (.ignored bit) (acquire unowned bit)
  | failure (bit) : Step unowned (.ignored bit) unowned
  | keep : Step unowned .keep unowned

structure Graph (Point : Type) where
  entry : Point
  edges : Point → List (Action × Point)

variable {Point : Type}

inductive Reaches (graph : Graph Point) : Point → Mask → Prop
  | entry : Reaches graph graph.entry 65534
  | step {source target before after action}
      (path : Reaches graph source before)
      (edge : (action, target) ∈ graph.edges source) (runs : Step before action after) :
      Reaches graph target after

def stable [DecidableEq Point] (graph : Graph Point) (points : List Point)
    (unowned : Point → Mask) : Bool :=
  points.contains graph.entry && unowned graph.entry == 65534 &&
    points.all fun point =>
      (graph.edges point).all fun (action, target) =>
        points.contains target && missing (unowned point) (needed action) == 0 &&
          join (unowned target) (transfer (unowned point) action) == unowned target

private theorem covered_step {before after source target : Mask} {action : Action}
    (covered : join source before = source) (runs : Step before action after)
    (propagated : join target (transfer source action) = target) :
    join target after = target := by
  apply BitVec.eq_of_getLsbD_eq
  intro index valid
  have first := congrArg (fun value : Mask => value.getLsbD index) covered
  have second := congrArg (fun value : Mask => value.getLsbD index) propagated
  cases runs <;> simp only [transfer, acquire, release, join, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true valid] at first second ⊢ <;> grind

theorem release_owned [DecidableEq Point] {graph : Graph Point} {points : List Point}
    {unowned : Point → Mask} (accepted : stable graph points unowned = true)
    {source target : Point} {actual bit : Mask} (path : Reaches graph source actual)
    (edge : (.release bit, target) ∈ graph.edges source) : missing actual bit = 0 := by
  simp only [stable, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq] at accepted
  have invariant : ∀ {point actual}, Reaches graph point actual →
      point ∈ points ∧ join (unowned point) actual = unowned point := by
    intro point absent reachable
    induction reachable with
    | entry =>
      refine ⟨accepted.1.1, ?_⟩
      rw [accepted.1.2]
      decide
    | @step source target before after action _ member runs ih =>
      obtain ⟨⟨present, _⟩, propagated⟩ := accepted.2 source ih.1 (action, target) member
      exact ⟨present, covered_step ih.2 runs propagated⟩
  obtain ⟨present, covered⟩ := invariant path
  have safe := (accepted.2 source present (.release bit, target) edge).1.2
  apply BitVec.eq_of_getLsbD_eq
  intro index _
  have absent := congrArg (fun value : Mask => value.getLsbD index) covered
  have allowed := congrArg (fun value : Mask => value.getLsbD index) safe
  simp only [join, needed, missing, BitVec.getLsbD_or, BitVec.getLsbD_and] at absent allowed ⊢
  grind

end Omega.Synchronization.Ownership

#print axioms Omega.Synchronization.Ownership.release_owned
