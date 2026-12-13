import PsiCoopISA

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi

def slot (op : BitOp) (i : Nat) : Nat :=
  match op with
  | .test => i
  | .set => 16 + i
  | .clear => 32 + i

private def entryAt (j : Nat) : Bytes :=
  if j < 16 then primitive .test j
  else if j < 32 then primitive .set (j - 16)
  else primitive .clear (j - 32)

def table : Bytes := (List.range 48).flatMap entryAt

theorem slot_lt (op : BitOp) (i : Nat) (h : i < 16) : slot op i < 48 := by
  cases op <;> simp only [slot] <;> omega

private theorem entry_size (j : Nat) : (entryAt j).length = 13 := by
  unfold entryAt
  split <;> try split
  all_goals rfl

private theorem layout_size (slots : List Nat) :
    (slots.flatMap entryAt).length = slots.length * 13 := by
  induction slots with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.flatMap_cons, List.length_append, entry_size, ih, List.length_cons]
    omega

theorem table_size : table.length = 624 := by
  rw [table, layout_size, List.length_range]

-- Split the layout at a slot boundary before taking the instruction bytes.
private theorem read_entry (j : Nat) (h : j < 48) :
    (table.drop (j * 13)).take 13 = entryAt j := by
  have inside : j < (List.range 48).length := by simpa using h
  have offset : (((List.range 48).take j).flatMap entryAt).length = j * 13 := by
    rw [layout_size, List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
  unfold table
  rw [← List.take_append_drop j (List.range 48), List.flatMap_append, ← offset,
    List.drop_left, List.drop_eq_getElem_cons inside, List.getElem_range, List.flatMap_cons,
    ← entry_size j, List.take_left]

theorem fetch (op : BitOp) (i : Nat) (h : i < 16) :
    (table.drop (slot op i * 13)).take 13 = primitive op i := by
  rw [read_entry _ (slot_lt op i h)]
  cases op with
  | test => simp [slot, entryAt, h]
  | set => simp [slot, entryAt, show ¬16 + i < 16 by omega, show 16 + i < 32 by omega]
  | clear => simp [slot, entryAt, show ¬32 + i < 16 by omega, show ¬32 + i < 32 by omega]

#print axioms slot_lt
#print axioms table_size
#print axioms fetch
end Omega.Synchronization.Coop
