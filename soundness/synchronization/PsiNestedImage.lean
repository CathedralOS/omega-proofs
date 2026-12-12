import PsiNested

namespace Omega.Synchronization.Psi.Nested

-- Each return occupies a node, including the end of a callback body or
-- handler. Both successors of every binary constructor belong to its row.
def nodes : Code → Nat
  | .ret => 1
  | .acquire _ k | .release _ k | .publish _ k | .wait _ k => nodes k + 1
  | .callback _ a b | .irq _ a b | .attempt _ a b => nodes a + nodes b + 1

def validIds : Code → Bool
  | .ret => true
  | .acquire x k | .release x k | .publish x k | .wait x k =>
    decide (1 ≤ x ∧ x ≤ 15) && validIds k
  | .callback x a b | .irq x a b | .attempt x a b =>
    decide (1 ≤ x ∧ x ≤ 15) && validIds a && validIds b

def wellFormed (rows : List Code) : Bool :=
  decide (1 ≤ rows.length ∧ rows.length ≤ 16) &&
    rows.all fun row => decide (1 ≤ nodes row ∧ nodes row ≤ 64) && validIds row

private def header : Bytes := [80, 83, 73, 83, 89, 78, 67, 2]

private def payload : Code → Bytes
  | .ret => [6, 0]
  | .acquire x k => 170 :: x.toUInt8 :: payload k
  | .release x k => 171 :: x.toUInt8 :: payload k
  | .publish x k => 172 :: x.toUInt8 :: payload k
  | .wait x k => 173 :: x.toUInt8 :: payload k
  | .callback x a b => 174 :: x.toUInt8 :: (payload a ++ payload b)
  | .irq x a b => 175 :: x.toUInt8 :: (payload a ++ payload b)
  | .attempt x a b => 176 :: x.toUInt8 :: (payload a ++ payload b)

def encode (rows : List Code) : Bytes :=
  header ++ [rows.length.toUInt8] ++ rows.flatMap fun row => (nodes row).toUInt8 :: payload row

-- Fuel bounds depth. The worker frame below independently bounds the
-- total number of nodes, so a missing child cannot consume another worker.
private def readTree : Nat → Bytes → Option (Code × Bytes)
  | depth + 1, opcode :: arg :: input => do
    if opcode.toNat = 6 then
      guard (arg = 0)
      return (.ret, input)
    let (first, rest) ← readTree depth input
    match opcode.toNat with
    | 170 => return (.acquire arg.toNat first, rest)
    | 171 => return (.release arg.toNat first, rest)
    | 172 => return (.publish arg.toNat first, rest)
    | 173 => return (.wait arg.toNat first, rest)
    | _ =>
      let (second, tail) ← readTree depth rest
      match opcode.toNat with
      | 174 => return (.callback arg.toNat first second, tail)
      | 175 => return (.irq arg.toNat first second, tail)
      | 176 => return (.attempt arg.toNat first second, tail)
      | _ => none
  | _, _ => none

private def readRows : Nat → Bytes → Option (List Code)
  | 0, [] => some []
  | count + 1, size :: input => do
    guard (1 ≤ size.toNat ∧ size.toNat ≤ 64)
    let (row, []) ← readTree size.toNat (input.take (2 * size.toNat)) | none
    let rows ← readRows count (input.drop (2 * size.toNat))
    return row :: rows
  | _, _ => none

private def parse (image : Bytes) : Option (List Code) := do
  guard (image.take header.length = header)
  let count :: input := image.drop header.length | none
  guard (1 ≤ count.toNat ∧ count.toNat ≤ 16)
  readRows count.toNat input

def decode (image : Bytes) : Option (List Code) := do
  let rows ← parse image
  if wellFormed rows = true ∧ encode rows = image then some rows else none

private theorem small {n : Nat} (h : n ≤ 64) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt (show n < 256 by omega)]

private theorem payload_length (c : Code) : (payload c).length = 2 * nodes c := by
  induction c <;> simp [nodes, payload, *] <;> omega

private theorem tree_roundtrip (c : Code) (tail : Bytes) (depth : Nat)
    (enough : nodes c ≤ depth) (ids : validIds c = true) :
    readTree depth (payload c ++ tail) = some (c, tail) := by
  induction c generalizing tail depth with
  | ret =>
    cases depth with
    | zero => simp [nodes] at enough
    | succ => rfl
  | acquire x k ih | release x k ih | publish x k ih | wait x k ih =>
    simp only [nodes] at enough
    simp only [validIds, Bool.and_eq_true, decide_eq_true_eq] at ids
    cases depth with
    | zero => omega
    | succ depth =>
      have back := ih tail depth (by omega) ids.2
      have same : x.toUInt8.toNat = x := small (by omega)
      simp [payload, readTree, back, same]
  | callback x a b left right | irq x a b left right | attempt x a b left right =>
    simp only [nodes] at enough
    simp only [validIds, Bool.and_eq_true, decide_eq_true_eq] at ids
    cases depth with
    | zero => omega
    | succ depth =>
      have first := left (payload b ++ tail) depth (by omega) ids.1.2
      have second := right tail depth (by omega) ids.2
      have same : x.toUInt8.toNat = x := small (by omega)
      simp [payload, List.append_assoc, readTree, first, second, same]

private theorem rows_roundtrip (rows : List Code)
    (valid : ∀ row ∈ rows, (1 ≤ nodes row ∧ nodes row ≤ 64) ∧ validIds row = true) :
    readRows rows.length (rows.flatMap fun row => (nodes row).toUInt8 :: payload row) = some rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨size, ids⟩ := valid row (by simp)
    have tree := tree_roundtrip row [] (nodes row) (Nat.le_refl _) ids
    rw [List.append_nil] at tree
    have back := ih fun c mem => valid c (by simp [mem])
    simp only [List.length_cons, List.flatMap_cons, List.cons_append, readRows, small size.2,
      guard, ite_eq_left size, Bind.bind, Option.bind, ← payload_length row, List.take_left,
      List.drop_left, tree, back]
    rfl

theorem roundtrip {rows : List Code} (ok : wellFormed rows = true) :
    decode (encode rows) = some rows := by
  have shape := ok
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at shape
  have size : rows.length.toUInt8.toNat = rows.length := small (by omega)
  have back := rows_roundtrip rows shape.2
  have parsed : parse (encode rows) = some rows := by
    simp only [parse, encode, List.append_assoc header, List.take_left, List.drop_left,
      List.cons_append, List.nil_append, size, guard, ite_eq_left shape.1,
      Bind.bind, Option.bind, ite_true, back]
    rfl
  simp [decode, parsed, ok]

-- In particular no suffix, alternate framing or missing branch can decode
-- to the same code as a canonical image.
theorem decode_exact {image : Bytes} {rows : List Code} :
    decode image = some rows ↔ wellFormed rows = true ∧ encode rows = image := by
  constructor
  · intro ok
    unfold decode at ok
    obtain ⟨decoded, _, accepted⟩ := Option.bind_eq_some_iff.mp ok
    split at accepted <;> try contradiction
    cases accepted
    assumption
  · rintro ⟨valid, rfl⟩
    exact roundtrip valid

#print axioms roundtrip
#print axioms decode_exact

end Omega.Synchronization.Psi.Nested
