import PsiBoundary
import PsiProduction

namespace Omega.Synchronization.Psi

-- Ordinary self-host PSITERM. Each field is fixed by the closed subset
-- except the number of operations, their tags and resource identities.
-- Equality covers every byte, including the selected entry and return.
private def le (width value : Nat) : Bytes :=
  (List.range width).map fun i => (value >>> (8 * i)).toUInt8

private def savedOp (index : Nat) (op : Op) : Bytes :=
  le 8 (index + 1) ++ [0, 0, (wireTag op).toUInt8] ++ le 8 (operand op) ++
    le 8 0 ++ le 8 0 ++ [0]

def savedImage (row : List Op) : Bytes :=
  -- Magic, format 321, vocabulary 144, entry #1, four empty tables.
  [80, 83, 73, 84, 69, 82, 77, 0] ++ le 2 321 ++ le 2 144 ++ [1] ++ le 8 1 ++ le 16 0 ++
  -- One anonymous unit machine with zero parameters and one block.
  le 4 1 ++ le 8 1 ++ le 4 0 ++ [2, 2, 0, 0] ++ le 4 0 ++ le 4 1 ++
  -- Block #1, no block parameters, all operation rows, return unit.
  le 8 1 ++ le 4 0 ++ le 4 row.length ++ (row.zipIdx.flatMap fun (op, i) => savedOp i op) ++
  [13] ++ le 8 1 ++ le 4 0

-- Use a separate entry for this vocabulary. Never try a second decoder
-- when a PSISYNC or a PSITERM check fails.
def validateSaved (reference : Rows) (image cert : Bytes) : Option (List Op) :=
  match reference with
  | [row] =>
    if !row.isEmpty && check ⟨[row], cert⟩ && decide (savedImage row = image)
    then some row else none
  | _ => none

theorem saved_exact {ref : Rows} {image cert : Bytes} {row : List Op} :
    validateSaved ref image cert = some row ↔
      ref = [row] ∧ row ≠ [] ∧ admitted ⟨[row], cert⟩ ∧ savedImage row = image := by
  cases ref with
  | nil => simp [validateSaved]
  | cons head tail =>
    cases tail with
    | cons => simp [validateSaved]
    | nil =>
      simp [validateSaved, admitted, and_assoc]
      grind

def validateBytes (source image ranks : ByteArray) : Option (List Op) :=
  if source.size ≤ 1024 ∧ image.size ≤ 2362 ∧ ranks.size = 15 then
    (reference? source).bind fun ref => validateSaved ref image.data.toList ranks.data.toList
  else none

theorem saved_refines {source image ranks : ByteArray} {row : List Op}
    (ok : validateBytes source image ranks = some row) :
    reference? source = some [row] ∧ savedImage row = image.data.toList ∧
    admitted ⟨[row], ranks.data.toList⟩ ∧
    (∀ s, Reaches (program [row]) s → ¬ InternalDeadlock s) ∧
    (∀ front rest, row = front ++ rest →
      ∃ s : State 1, front.foldlM flagStep emptyFlags = some (flags (s 0)) ∧
        Reaches (program [row]) s ∧ (s 0).code = rest ∧ (s 0).held.Nodup) ∧
    (∃ f, production row = some f ∧ ∀ x, f.held x = false) := by
  unfold validateBytes at ok
  split at ok <;> try contradiction
  obtain ⟨ref, parsed, valid⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl, _, accepted, same⟩ := saved_exact.mp valid
  exact ⟨parsed, same, accepted, omega_deadlock_free _ accepted,
    production_refines accepted, production_complete _ _ accepted⟩

-- Each observation contains both full tables, then the next instruction,
-- if any. Recompute from the prefix to make every comparison independent.
def snapshot (f : Flags) : Bytes :=
  (List.range 16).flatMap fun x => [(f.held x).toUInt8, (f.sent x).toUInt8]

def instruction : List Op → Bytes
  | [] => []
  | op :: _ => [(wireTag op).toUInt8, (operand op).toUInt8]

def frame (row : List Op) (pc : Nat) : Bytes :=
  match (row.take pc).foldlM flagStep emptyFlags with
  | some f => snapshot f ++ instruction (row.drop pc)
  | none => []

def receipt (row : List Op) : Bytes :=
  (List.range (row.length + 1)).flatMap (frame row)

def verifyReceipt (row : List Op) (status : UInt32) (observed : ByteArray) : Bool :=
  decide (status = 0 ∧ observed.data.toList = receipt row)

theorem receipt_sound {source image ranks : ByteArray} {row : List Op}
    (ok : validateBytes source image ranks = some row)
    {status : UInt32} {observed : ByteArray}
    (verified : verifyReceipt row status observed = true) :
    status = 0 ∧ ∃ frames : List Bytes, observed.data.toList = frames.flatten ∧ frames.length = row.length + 1 ∧
      ∀ i, i ≤ row.length → ∃ s : State 1, Reaches (program [row]) s ∧
        (s 0).code = row.drop i ∧
        frames[i]? = some (snapshot (flags (s 0)) ++ instruction (s 0).code) := by
  obtain ⟨exitOk, same⟩ := of_decide_eq_true verified
  refine ⟨exitOk, (List.range (row.length + 1)).map (frame row), same, by simp, ?_⟩
  intro i hi
  obtain ⟨s, run, path, code, _⟩ :=
    (saved_refines ok).2.2.2.2.1 (row.take i) (row.drop i) (List.take_append_drop i row).symm
  refine ⟨s, path, code, ?_⟩
  have lt : i < row.length + 1 := Nat.lt_succ_of_le hi
  simp [lt, frame, run, code]

#print axioms saved_exact
#print axioms saved_refines
#print axioms receipt_sound
end Omega.Synchronization.Psi
