import PsiCore

namespace Omega.Synchronization.Psi

abbrev Rows := List (List Op)
abbrev Bytes := List UInt8

-- A separate profile. Normal saved Psi starts with PSITERM and uses
-- different meanings for the four pre-erasure operation numbers.
def magic : Bytes := [80, 83, 73, 83, 89, 78, 67, 1]

def operand : Op → Nat
  | .acquire x | .release x | .publish x | .wait x => x

def tag : Op → UInt8
  | .acquire _ => 170
  | .release _ => 171
  | .publish _ => 172
  | .wait _ => 173

def wellFormed (rows : Rows) : Bool :=
  decide (1 ≤ rows.length ∧ rows.length ≤ 16) &&
    rows.all fun row => decide (row.length < 64) &&
      row.all fun op => decide (1 ≤ operand op ∧ operand op ≤ 15)

-- This independent serialization is also the translation validator's
-- specification. No length, identity or immediate may be truncated.
def encode (rows : Rows) : Bytes :=
  magic ++ [rows.length.toUInt8] ++ rows.flatMap fun row =>
    (row.length + 1).toUInt8 :: (
      (row.flatMap fun op => [tag op, (operand op).toUInt8]) ++ [6, 0])

private def operation (t x : UInt8) : Option Op :=
  match t.toNat with
  | 170 => some (.acquire x.toNat)
  | 171 => some (.release x.toNat)
  | 172 => some (.publish x.toNat)
  | 173 => some (.wait x.toNat)
  | _ => none

private def row? : Nat → Bytes → Option (List Op × Bytes)
  | 0, 6 :: 0 :: rest => some ([], rest)
  | k+1, t :: x :: rest => do
    let op ← operation t x
    let (tail, bytes) ← row? k rest
    return (op :: tail, bytes)
  | _, _ => none

private def rows? : Nat → Bytes → Option Rows
  | 0, [] => some []
  | k+1, count :: bytes => do
    guard (1 ≤ count.toNat ∧ count.toNat ≤ 64)
    let (row, rest) ← row? (count.toNat - 1) bytes
    return row :: (← rows? k rest)
  | _, _ => none

def decode (bytes : Bytes) : Option Rows := do
  guard (bytes.take magic.length = magic)
  let count :: payload := bytes.drop magic.length | none
  guard (1 ≤ count.toNat ∧ count.toNat ≤ 16)
  let rows ← rows? count.toNat payload
  guard (wellFormed rows)
  return rows

private theorem small {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

private theorem op_roundtrip (op : Op) (h : operand op ≤ 15) :
    operation (tag op) (operand op).toUInt8 = some op := by
  have eq := small (n := operand op) (by omega)
  cases op <;> simp [tag, operand, operation] at eq ⊢ <;> exact eq

private theorem row_roundtrip (xs : List Op) (tail : Bytes)
    (ok : ∀ op ∈ xs, operand op ≤ 15) :
    row? xs.length ((xs.flatMap fun op => [tag op, (operand op).toUInt8]) ++ [6, 0] ++ tail)
      = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons op xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append, row?,
      op_roundtrip op (ok op (by simp)), ih (fun x h => ok x (by simp [h]))]
    rfl

private theorem rows_roundtrip (rows : Rows)
    (ok : ∀ r ∈ rows, r.length < 64 ∧ ∀ op ∈ r, operand op ≤ 15) :
    rows? rows.length (rows.flatMap fun row => (row.length + 1).toUInt8 :: (
      (row.flatMap fun op => [tag op, (operand op).toUInt8]) ++ [6, 0])) = some rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨bound, valid⟩ := ok row (by simp)
    have size : (row.length + 1).toUInt8.toNat = row.length + 1 := small (by omega)
    have fits : 1 ≤ row.length + 1 ∧ row.length + 1 ≤ 64 := by omega
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, rows?, size,
      Nat.add_sub_cancel, row_roundtrip row _ valid, guard, ite_eq_left fits, Bind.bind, Option.bind]
    rw [ih (fun x h => ok x (by simp [h]))]
    rfl

theorem roundtrip {rows : Rows} (valid : wellFormed rows = true) :
    decode (encode rows) = some rows := by
  have shape := valid
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at shape
  have size : rows.length.toUInt8.toNat = rows.length := small (by omega)
  have back := rows_roundtrip rows fun r h =>
    ⟨(shape.2 r h).1, fun op mem => ((shape.2 r h).2 op mem).2⟩
  simp only [decode, encode, List.append_assoc magic, List.take_left, List.drop_left,
    List.cons_append, List.nil_append, size, guard, ite_eq_left shape.1, Bind.bind, Option.bind, ite_true]
  rw [back]
  simp [valid]

#print axioms roundtrip

structure Executable where
  code : Rows
  certificate : Bytes

def program (rows : Rows) : Program rows.length := rows.get

-- The certificate supplies only the rank of each resource, never the
-- inventory of workers, their dependencies or a claimed acceptance bit.
def rank (certificate : Bytes) (id : Nat) : Nat :=
  (certificate[id - 1]?.getD 0).toNat

def check (p : Executable) : Bool :=
  wellFormed p.code && decide (p.certificate.length = 15) &&
    Workers.admit (rank p.certificate) (canonical (program p.code))

def admitted (p : Executable) : Prop := check p = true

def Reachable (p : Executable) := Reaches (program p.code)

-- The reference is supplied by the caller separately from the producer.
-- This first version requires exact operation and resource preservation.
def load (reference : Rows) (image cert : Bytes) : Option Executable := do
  let output ← decode image
  let p : Executable := ⟨output, cert⟩
  if output = reference ∧ encode output = image ∧ check p = true then some p else none

theorem validated {reference : Rows} {image cert : Bytes} {p : Executable}
    (ok : load reference image cert = some p) :
    p.code = reference ∧ encode p.code = image ∧ p.certificate = cert ∧ admitted p := by
  unfold load at ok
  cases dec : decode image <;> simp [dec] at ok
  obtain ⟨⟨same, exactBytes, accepted⟩, rfl⟩ := ok
  exact ⟨same, exactBytes, rfl, accepted⟩

#print axioms validated
end Omega.Synchronization.Psi
