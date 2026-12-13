import PsiLimits

namespace Omega.Synchronization.Psi

-- Fetch only from the validated wire image. All opcodes and resource
-- identities are in the low byte, at offsets 10 and 11 of each operation.
private def fetchRows : Nat → Bytes → Bytes
  | 0, _ => [6, 0]
  | count + 1, bytes =>
    (bytes[10]?.getD 0 - 18) :: bytes[11]?.getD 0 :: fetchRows count (bytes.drop 36)

-- This is a projection after validation. It cannot authorize execution.
def fetchCompact (image : Bytes) : Bytes :=
  let count := (image.length - 94) / 36
  if count ≤ 63 ∧ image.length = 94 + 36 * count then
    magic ++ [1, (count + 1).toUInt8] ++ fetchRows count (image.drop 81)
  else []

private theorem fetch_payload (row : List Op) (header : Bytes) (emit : Op × Nat → Bytes)
    (term id args : Bytes) (size : header.length = 81)
    (step : ∀ op index count tail,
      fetchRows (count + 1) (emit (op, index) ++ tail) =
        tag op :: (operand op).toUInt8 :: fetchRows count tail) :
    fetchRows row.length ((header ++ row.zipIdx.flatMap emit ++ term ++ id ++ args).drop 81) =
      (row.flatMap fun op => [tag op, (operand op).toUInt8]) ++ [6, 0] := by
  rw [← size, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left]
  generalize 0 = start
  induction row generalizing start with
  | nil => rfl
  | cons op row ih =>
    simp only [List.length_cons, List.zipIdx_cons, List.flatMap_cons, List.append_assoc,
      step, List.cons_append, List.nil_append]
    rw [ih]

theorem fetch_exact {row : List Op} {cert : Bytes} (accepted : admitted ⟨[row], cert⟩) :
    fetchCompact (savedImage row) = encode [row] := by
  have bound := (admitted_fits accepted).1
  unfold fetchCompact
  have count : ((savedImage row).length - 94) / 36 = row.length := by
    rw [saved_length]
    omega
  rw [count]
  simp only [ite_eq_left (And.intro bound (saved_length row)), encode, List.length_singleton,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  congr 3
  unfold savedImage
  apply fetch_payload
  · rfl
  · intro op index count tail
    change ((wireTag op).toUInt8 - 18) :: (operand op >>> 0).toUInt8 :: fetchRows count tail = _
    rw [Nat.shiftRight_zero]
    cases op <;> simp [wireTag, tag]

#print axioms fetch_exact
end Omega.Synchronization.Psi
