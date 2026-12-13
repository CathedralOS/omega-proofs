import PsiSaved

namespace Omega.Synchronization.Psi

private theorem uniform_length {α : Type} (xs : List α) (f : α → Bytes) (width : Nat)
    (fixed : ∀ x, (f x).length = width) :
    (xs.flatMap f).length = width * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, fixed, ih, List.length_cons, Nat.mul_succ]
    exact Nat.add_comm _ _

-- The fixed prefix takes 81 bytes. The ReturnUnit terminator takes 13.
theorem saved_length (row : List Op) : (savedImage row).length = 94 + 36 * row.length := by
  unfold savedImage
  simp only [List.length_append]
  rw [uniform_length _ _ 36, List.length_zipIdx]
  · change 81 + 36 * row.length + 1 + 8 + 4 = _
    omega
  · intro pair
    cases pair
    rfl

-- Eight bytes of magic, two counts and a two-byte return instruction.
theorem compact_length (row : List Op) :
    (encode [row]).length = 10 + 2 * (row.length + 1) := by
  simp only [encode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.length_cons, List.length_nil]
  rw [uniform_length _ _ 2, show magic.length = 8 from rfl]
  · omega
  · intro
    rfl

theorem saved_fits_iff (row : List Op) :
    (savedImage row).length ≤ 2362 ↔ row.length ≤ 63 := by
  rw [saved_length]
  constructor <;> intro bound <;> omega

theorem compact_fits_iff (row : List Op) :
    (encode [row]).length ≤ 138 ↔ row.length ≤ 63 := by
  rw [compact_length]
  constructor <;> intro bound <;> omega

theorem admitted_fits {row : List Op} {cert : Bytes} (ok : admitted ⟨[row], cert⟩) :
    row.length ≤ 63 ∧ row.length + 1 ≤ 64 ∧
    (savedImage row).length ≤ 2362 ∧ (encode [row]).length ≤ 138 ∧ cert.length = 15 := by
  simp only [admitted, check, wellFormed, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ok
  have size := (ok.1.1.2 row (by simp)).1
  rw [saved_fits_iff, compact_fits_iff]
  exact ⟨by omega, size, by omega, by omega, ok.1.2⟩

-- One count byte and up to 64 pairs per worker, including return.
private theorem payload_bound (rows : Rows) (small : ∀ row ∈ rows, row.length < 64) :
    (rows.flatMap fun row => (row.length + 1).toUInt8 ::
      ((row.flatMap fun op => [tag op, (operand op).toUInt8]) ++ [6, 0])).length ≤
      129 * rows.length := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have size := small row (by simp)
    have tail := ih fun x member => small x (by simp [member])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    rw [uniform_length row _ 2]
    · omega
    · intro
      rfl

theorem image_fits {rows : Rows} (ok : wellFormed rows = true) : (encode rows).length ≤ 2073 := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have bound := payload_bound rows fun x member => (ok.2 x member).1
  simp only [encode, List.length_append, List.length_cons, List.length_nil,
    show magic.length = 8 from rfl]
  omega

#print axioms saved_length
#print axioms compact_length
#print axioms saved_fits_iff
#print axioms compact_fits_iff
#print axioms admitted_fits
#print axioms image_fits
end Omega.Synchronization.Psi
