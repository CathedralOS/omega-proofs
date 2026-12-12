import Order

namespace Omega.Synchronization.Extraction
open Order

-- The mask operations in the lowered checker. Bits 1 through 15 denote
-- exact lock identities. A successful attempt adds a hold without a wait.
def acquire (held lock : Mask) := held ||| lock
def release (held lock : Mask) := held &&& ~~~lock
def insert (row lock : Mask) := row ||| lock
def merge (old incoming : Mask) := old ||| incoming

def valid (i : Nat) : Bool := decide (0 < i) && decide (i ≤ 15)

-- Checking that adding the edge would leave the graph unchanged lets us
-- certify a graph independently of the order in which the scanner built it.
def recorded (g : Graph) (held : Mask) (lock : Nat) : Bool :=
  (List.range 16).all fun x =>
    (held &&& bit x) == 0 || insert (g.edges x) (bit lock) == g.edges x

def scan (g : Graph) (held : Mask) (sent : List Nat) : Workers.Code → Bool
  | .done => held == 0
  | .acquire lock next =>
      valid lock && !held.getLsbD lock && recorded g (release held (bit lock)) lock &&
        scan g (acquire held (bit lock)) sent next
  | .release lock next =>
      held.getLsbD lock && scan g (release held (bit lock)) sent next
  | .attempt lock yes no =>
      valid lock && (held.getLsbD lock || scan g (acquire held (bit lock)) sent yes) &&
        scan g held sent no
  | .branch left right => scan g held sent left && scan g held sent right
  | .publish signal next => scan g held (signal :: sent) next
  | .wait signal next => sent.contains signal && scan g held sent next

private structure Represents (held : List Nat) (mask : Mask) : Prop where
  unique : held.Nodup
  inRange : ∀ x ∈ held, valid x = true
  exactBits : ∀ x, x ∈ held ↔ mask.getLsbD x = true

private theorem bit_at {lock : Nat} (ok : valid lock = true) (i : Nat) :
    (bit lock).getLsbD i = decide (i = lock) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [bit, BitVec.getLsbD_shiftLeft]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

private theorem added {held : List Nat} {mask : Mask} {x : Nat}
    (rep : Represents held mask) (ok : valid x = true) (absent : mask.getLsbD x = false) :
    Represents (x :: held) (acquire mask (bit x)) := by
  constructor
  · simp [rep.unique, rep.exactBits, absent]
  · intro y member
    rcases List.mem_cons.mp member with rfl | later
    · exact ok
    · exact rep.inRange _ later
  · intro i
    simp [acquire, BitVec.getLsbD_or, bit_at ok, rep.exactBits, or_comm]

private theorem removed {held : List Nat} {mask : Mask} {x : Nat}
    (rep : Represents held mask) (present : mask.getLsbD x = true) :
    Represents (held.erase x) (release mask (bit x)) := by
  have ok := rep.inRange x ((rep.exactBits _).mpr present)
  refine ⟨rep.unique.erase _, ?_, ?_⟩
  · exact fun i mem => rep.inRange i (rep.unique.mem_erase_iff.mp mem).2
  · intro i
    rw [rep.unique.mem_erase_iff, rep.exactBits]
    simp only [release, BitVec.getLsbD_and, BitVec.getLsbD_not, bit_at ok, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    have bound : mask.getLsbD i = true → i < 16 := by
      intro member
      have within := rep.inRange i ((rep.exactBits _).mpr member)
      simp [valid] at within
      omega
    grind

private theorem has_bit {row : Mask} {x : Nat} (ok : valid x = true)
    (present : row.getLsbD x = true) : row &&& bit x ≠ 0 := by
  intro empty
  have test := congrArg (fun b : Mask => b.getLsbD x) empty
  simp [BitVec.getLsbD_and, bit_at ok, present] at test

private theorem covers {held : List Nat} {mask : Mask} {g : Graph} {y : Nat}
    (rep : Represents held mask) (ok : valid y = true) (free : mask.getLsbD y = false)
    (stored : recorded g (release mask (bit y)) y = true) :
    ∀ x ∈ held, indexed g x y = true := by
  intro x member
  have within := rep.inRange x member
  have bitX := (rep.exactBits _).mp member
  have bound := within
  simp [valid] at bound
  have active : (release mask (bit y)).getLsbD x = true := by
    have ne : x ≠ y := by intro eq; subst x; simp [free] at bitX
    have lt : x < 16 := by omega
    simp only [release, BitVec.getLsbD_and, BitVec.getLsbD_not, bit_at ok, bitX]
    simp [ne, lt]
  have seen := List.all_eq_true.mp stored x (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at seen
  have addedEdge := seen.resolve_left (has_bit within active)
  have target := congrArg (fun b : Mask => b.getLsbD y) addedEdge
  simp [insert, BitVec.getLsbD_or, bit_at ok] at target
  have witness := has_bit ok target
  simp [valid] at ok
  simp only [indexed, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨⟨⟨bound, ok.1⟩, ok.2⟩, witness⟩

private theorem checked {g : Graph} {held sent mask} {code : Workers.Code}
    (rep : Represents held mask) (accepted : scan g mask sent code = true) :
    Workers.verify (indexed g) held sent code = true := by
  induction code generalizing held mask sent <;>
    simp only [scan, Workers.verify, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.contains_iff_mem] at accepted ⊢
  case done =>
    have empty := beq_iff_eq.mp accepted
    cases held with
    | nil => rfl
    | cons x xs =>
      have member := (rep.exactBits x).mp (by simp)
      simp [empty] at member
  case acquire lock next ih =>
    obtain ⟨⟨⟨ok, free⟩, recorded⟩, rest⟩ := accepted
    exact ⟨covers rep ok free recorded, ih (added rep ok free) rest⟩
  case release lock next ih =>
    exact ⟨(rep.exactBits _).mpr accepted.1, ih (removed rep accepted.1) accepted.2⟩
  case attempt lock yes no yesIH noIH =>
    obtain ⟨⟨ok, success⟩, failure⟩ := accepted
    refine ⟨?_, noIH rep failure⟩
    cases holds : mask.getLsbD lock with
    | true => exact Or.inl ((rep.exactBits _).mpr holds)
    | false => exact Or.inr (yesIH (added rep ok holds) (success.resolve_left (by simp [holds])))
  case branch left right l r => exact ⟨l rep accepted.1, r rep accepted.2⟩
  case publish signal next ih => exact ih rep accepted
  case wait signal next ih => exact ⟨accepted.1, ih rep accepted.2⟩

def check {n : Nat} (g : Graph) (program : Fin n → Workers.Code) :=
  (List.finRange n).all fun worker => scan g 0 [] (program worker)

theorem coverage {n : Nat} {g : Graph} {program : Fin n → Workers.Code}
    (ok : check g program = true) : Workers.checkEdges (indexed g) program = true := by
  have start : Represents [] 0 := ⟨by simp, by simp, by simp⟩
  exact List.all_eq_true.mpr fun i member => checked start (List.all_eq_true.mp ok i member)

-- At a CFG join the held mask is conservative. If the edge was recorded
-- for the union, it was recorded for every incoming path.
theorem merged_edges {g : Graph} {left right : Mask} {y : Nat}
    (complete : recorded g (merge left right) y = true) :
    recorded g left y = true ∧ recorded g right y = true := by
  simp only [recorded, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at complete ⊢
  have both : ∀ x ∈ List.range 16, (left &&& bit x = 0 ∧ right &&& bit x = 0) ∨
      insert (g.edges x) (bit y) = g.edges x := by
    intro x member
    rcases complete x member with zero | added
    · left
      constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
        have atBit := congrArg (fun b : Mask => b.getLsbD i) zero <;>
        simp only [merge, BitVec.getLsbD_and, BitVec.getLsbD_or] at atBit ⊢ <;>
        grind
    · exact Or.inr added
  exact ⟨fun x h => (both x h).imp_left And.left, fun x h => (both x h).imp_left And.right⟩

private def order : Graph where
  edges := fun i => if i = 15 then bit 1 else 0
  rank := fun i => if i = 15 then 1 else 0

private def attempt : Workers.Code :=
  .attempt 15 (.acquire 1 (.release 1 (.release 15 .done))) .done

example : scan order 0 [] attempt = true := by decide
example : scan {order with edges := fun _ => 0} 0 [] attempt = false := by decide
example : scan order 0 [] (.attempt 15 .done .done) = false := by decide
example : scan order 0 [] (.acquire 16 (.release 16 .done)) = false := by decide

end Omega.Synchronization.Extraction

#print axioms Omega.Synchronization.Extraction.coverage
#print axioms Omega.Synchronization.Extraction.merged_edges
