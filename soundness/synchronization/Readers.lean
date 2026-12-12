-- Declaration numbers index a 64 by 64 bitmap. Zero is never a reader.
namespace Omega.Synchronization.Readers

abbrev Word := BitVec 64
abbrev Scope := Nat → Word

def row (id : Nat) := id >>> 6
def column (id : Nat) := id &&& 63
def mask (id : Nat) : Word := 1#64 <<< column id
def record (old : Word) (id : Nat) := old ||| mask id
def contains (word : Word) (id : Nat) := (word &&& mask id) != 0
def valid (id : Nat) := decide (id > 0) && decide (row id < 64)

def readers : List Nat → Scope
  | [], _ => 0
  | id :: rest, index =>
    let old := readers rest index
    if valid id && row id == index then record old id else old

def covered (scope : Scope) (id : Nat) := valid id && contains (scope (row id)) id

private theorem split_id (id : Nat) :
    row id = id / 64 ∧ column id = id % 64 := by
  exact ⟨Nat.shiftRight_eq_div_pow id 6, Nat.and_two_pow_sub_one_eq_mod id 6⟩

private theorem mask_bit (id bit : Nat) :
    (mask id).getLsbD bit = decide (bit = column id) := by
  have bound : column id < 64 := by rw [(split_id id).2]; omega
  rw [Bool.eq_iff_iff]
  simp only [mask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
    Bool.and_eq_true, decide_eq_true_eq]
  simp
  omega

private theorem contains_bit (word : Word) (id : Nat) :
    contains word id = true ↔ word.getLsbD (column id) = true := by
  rw [contains, bne_iff_ne]
  constructor
  · intro nonzero
    apply Classical.byContradiction
    intro h
    apply nonzero
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_and, mask_bit]
    by_cases eq : i = column id <;> simp [eq] <;> grind
  · intro present zero
    have bit := congrArg (fun w : Word => w.getLsbD (column id)) zero
    simp [BitVec.getLsbD_and, mask_bit, present] at bit

theorem scope_exact (trace : List Nat) (id : Nat) :
    covered (readers trace) id = true ↔ 0 < id ∧ id < 4096 ∧ id ∈ trace := by
  have range (n : Nat) : valid n = true ↔ 0 < n ∧ n < 4096 := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, (split_id n).1]
    omega
  simp only [covered, Bool.and_eq_true, range, contains_bit]
  induction trace with
  | nil => simp [readers]
  | cons x xs ih =>
    have identity : row x = row id ∧ column id = column x ↔ id = x := by
      rw [(split_id x).1, (split_id id).1, (split_id x).2, (split_id id).2]
      omega
    rw [List.mem_cons, readers]
    split
    · rename_i same
      simp only [Bool.and_eq_true, beq_iff_eq, range] at same
      simp only [record, BitVec.getLsbD_or, mask_bit, Bool.or_eq_true, decide_eq_true_eq]
      grind
    · rename_i other
      simp only [Bool.and_eq_true, beq_iff_eq, range] at other
      grind

end Omega.Synchronization.Readers

#print axioms Omega.Synchronization.Readers.scope_exact
