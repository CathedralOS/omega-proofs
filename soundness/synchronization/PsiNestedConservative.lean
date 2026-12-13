import PsiNestedAdmission

namespace Omega.Synchronization.Psi.Nested

-- Embed the old instruction stream as a tree with one return leaf.
def straight : List Op → Code
  | [] => .ret
  | .acquire x :: xs => .acquire x (straight xs)
  | .release x :: xs => .release x (straight xs)
  | .publish x :: xs => .publish x (straight xs)
  | .wait x :: xs => .wait x (straight xs)

def embedThread (t : Psi.Thread) : Thread := ⟨t.held, t.sent, straight t.code, []⟩

variable {n : Nat}

theorem straight_check (r : Nat → Nat) (held sent : List Nat) (row : List Op) :
    verify r [] held sent (straight row) =
      Workers.verify (Workers.descending r) held sent (Psi.extract row) := by
  induction row generalizing held sent with
  | nil => rfl
  | cons op row ih =>
    cases op <;> simp [straight, verify, Psi.extract, Workers.verify, Workers.descending, ih]

theorem conservative_check (r : Nat → Nat) (p : Psi.Program n) :
    check r (fun i => straight (p i)) = Workers.admit r (Psi.canonical p) := by
  simp [check, Workers.admit, Workers.checkEdges, straight_check, Psi.canonical]

private theorem straight_size (row : List Op) : nodes (straight row) = row.length + 1 := by
  induction row with
  | nil => rfl
  | cons op tail ih => cases op <;> simp [straight, nodes, ih]

private theorem straight_ids (row : List Op) :
    validIds (straight row) = row.all (fun op => decide (1 ≤ operand op ∧ operand op ≤ 15)) := by
  induction row with
  | nil => rfl
  | cons op tail ih => rw [List.all_cons]; cases op <;> simp only [straight, validIds, ih] <;> rfl

theorem conservative_shape (rows : Rows) :
    wellFormed (rows.map straight) = Psi.wellFormed rows := by
  simp [wellFormed, Psi.wellFormed, List.all_map, Function.comp_def, straight_size,
    straight_ids, Nat.lt_iff_add_one_le]

-- Equality of optional successors reflects refusals in both directions.
-- IRQ delivery has no influence on a straight-line worker.
theorem conservative_step (s : Psi.State n) (i : Fin n) (d : Bool) :
    next? (fun j => embedThread (s j)) i d = (Psi.next? s i).map embedThread := by
  have avail : free (fun j => embedThread (s j)) = Psi.free s := by
    funext x
    simp [free, Psi.free, owned, suspended, embedThread]
  have signalled : ready (fun j => embedThread (s j)) = Psi.ready s := rfl
  rw [next?, avail, signalled]
  cases code : (s i).code with
  | nil => simp [step, embedThread, straight, code, Psi.next?]
  | cons head tail =>
    cases head <;> simp [step, embedThread, straight, code, Psi.next?] <;>
      split <;> rfl

theorem conservative_finish (t : Psi.Thread) :
    finished (embedThread t) = Psi.finished t := by
  cases code : t.code with
  | nil => simp [finished, embedThread, straight, code, Psi.finished]
  | cons op tail => cases op <;> simp [finished, embedThread, straight, code, Psi.finished]

theorem version_separation (v1 : Rows) (v2 : List Code) :
    Psi.encode v1 ≠ encode v2 := by
  intro eq
  have version := congrArg (fun bytes : Bytes => bytes[7]?) eq
  change some (1 : UInt8) = some (2 : UInt8) at version
  contradiction

#print axioms conservative_shape
#print axioms conservative_check
#print axioms conservative_step
#print axioms conservative_finish
#print axioms version_separation
end Omega.Synchronization.Psi.Nested
