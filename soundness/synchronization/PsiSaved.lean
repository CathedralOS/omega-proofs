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

#print axioms saved_exact
#print axioms saved_refines
end Omega.Synchronization.Psi
