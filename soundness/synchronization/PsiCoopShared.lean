import PsiClosure
import PsiX86Registers

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi
open Omega.Synchronization.X64

variable {n : Nat}

def Agrees (s : Nested.State n) (r : X64.Regs) : Prop :=
  (∀ x, r.locks.getLsbD x = !(Nested.free s x)) ∧
  (∀ x, r.signals.getLsbD x = Nested.ready s x)

def effect (r : X64.Regs) : Nested.Code → X64.Regs
  | .acquire x _ | .attempt x _ _ => { r with locks := setBit r.locks x }
  | .release x _ => { r with locks := clearBit r.locks x }
  | .publish x _ => { r with signals := setBit r.signals x }
  | _ => r

def index : Nested.Code → Nat
  | .ret => 0
  | .acquire x _ | .attempt x _ _ | .release x _ | .publish x _ | .wait x _
  | .callback x _ _ | .irq x _ _ => x

theorem initial_agrees (p : Nested.Program n) : Agrees (Nested.initial p) ⟨0, 0⟩ := by
  simp [Agrees, Nested.initial, Nested.owned, Nested.suspended, Nested.free, Nested.ready]

-- A set bit represents membership in the union over workers. For
-- locks this includes ownership in suspended activation records.
private def Tracks (items : Nested.Thread → List Nat) (s : Nested.State n) (v : BitVec 32) :=
  ∀ y, v.getLsbD y = true ↔ ∃ j, y ∈ items (s j)

variable {s : Nested.State n} {r : X64.Regs} {i : Fin n} {d : Bool} {t : Nested.Thread}
variable {items : Nested.Thread → List Nat} {v : BitVec 32} {x : Nat}

private theorem tracks_iff :
    Agrees s r ↔ Tracks Nested.owned s r.locks ∧ Tracks Nested.Thread.sent s r.signals := by
  constructor
  · rintro ⟨a, b⟩
    simp [Tracks, a, b, Nested.free, Nested.ready]
  · rintro ⟨a, b⟩
    constructor
    · intro x
      rw [Bool.eq_iff_iff, a]
      simp [Nested.free]
    · intro x
      rw [Bool.eq_iff_iff, b]
      simp [Nested.ready]

private theorem one_bit (lt : x < 32) (y : Nat) :
    (1#32 <<< x).getLsbD y = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.getLsbD_shiftLeft]
  omega

private theorem same_at {y : Nat} (tracks : Tracks items s v)
    (same : y ∈ items t ↔ y ∈ items (s i)) :
    v.getLsbD y = true ↔ ∃ j, y ∈ items (Nested.update s i t j) := by
  rw [tracks]
  have eq (j : Fin n) : y ∈ items (Nested.update s i t j) ↔ y ∈ items (s j) := by
    by_cases here : j = i
    · simpa [Nested.update, here] using same
    · simp [Nested.update, here]
  simp only [eq]

private theorem unchanged (tracks : Tracks items s v) (same : items t = items (s i)) :
    Tracks items (Nested.update s i t) v :=
  fun _ => same_at tracks (by rw [same])

-- Test-and-set leaves a busy bit high without transferring ownership.
private theorem set (tracks : Tracks items s v) (lt : x < 32)
    (other : ∀ y, y ≠ x → (y ∈ items t ↔ y ∈ items (s i)))
    (present : ∃ j, x ∈ items (Nested.update s i t j)) :
    Tracks items (Nested.update s i t) (setBit v x) := by
  intro y
  simp only [setBit, BitVec.getLsbD_or, one_bit lt]
  by_cases eq : y = x
  · subst y
    simp [present]
  · simpa [Ne.symm eq] using same_at tracks (other y eq)

private theorem inserted (tracks : Tracks items s v) (lt : x < 32)
    (added : items t = x :: items (s i)) :
    Tracks items (Nested.update s i t) (setBit v x) := by
  apply set tracks lt
  · intro y ne
    simp [added, ne]
  · exact ⟨i, by simp [Nested.update, added]⟩

private theorem retained (tracks : Tracks items s v) (lt : x < 32)
    (busy : v.getLsbD x = true) (same : items t = items (s i)) :
    Tracks items (Nested.update s i t) (setBit v x) := by
  apply set tracks lt
  · intro y _
    rw [same]
  · exact (unchanged tracks same x).mp busy

private theorem released (tracks : Tracks Nested.owned s v) (lt : x < 32)
    (unique : Nested.Ownership.Exclusive s) (owns : x ∈ Nested.owned (s i))
    (removed : Nested.owned t = (Nested.owned (s i)).erase x) :
    Tracks Nested.owned (Nested.update s i t) (clearBit v x) := by
  intro y
  by_cases eq : y = x
  · subst y
    simp only [clearBit, BitVec.getLsbD_and, BitVec.getLsbD_not, one_bit lt]
    simp only [decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, false_iff]
    rintro ⟨j, holds⟩
    by_cases same : j = i
    · simp [Nested.update, same, removed, (unique.1 i).mem_erase_iff] at holds
    · exact same (unique.2 j i x (by simpa [Nested.update, same] using holds) owns)
  · have different : y ∈ Nested.owned t ↔ y ∈ Nested.owned (s i) := by
      simp [removed, (unique.1 i).mem_erase_iff, eq]
    have equal : (clearBit v x).getLsbD y = v.getLsbD y := by
      by_cases inside : y < 32
      · simp only [clearBit, BitVec.getLsbD_and, BitVec.getLsbD_not, one_bit lt]
        simp [inside, Ne.symm eq]
      · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt inside)]
    rw [equal]
    exact same_at tracks different

theorem preserve (agree : Agrees s r) (unique : Nested.Ownership.Exclusive s)
    (lt : index (s i).code < 32) (step : Nested.next? s i d = some t) :
    Agrees (Nested.update s i t) (effect r (s i).code) := by
  obtain ⟨locks, signals⟩ := tracks_iff.mp agree
  apply tracks_iff.mpr
  unfold Nested.next? at step
  cases code : (s i).code <;> simp only [Nested.step, code, index, effect] at lt step ⊢
  case ret =>
    cases stack : (s i).stack with
    | nil => simp [stack] at step
    | cons f fs =>
      simp [stack] at step
      obtain ⟨clear, rfl⟩ := step
      exact ⟨unchanged locks (by simp [Nested.owned, Nested.suspended, stack, clear]),
             unchanged signals rfl⟩
  case acquire =>
    split at step <;> cases step
    exact ⟨inserted locks lt rfl, unchanged signals rfl⟩
  case attempt x _ _ =>
    split at step <;> cases step
    · exact ⟨inserted locks lt rfl, unchanged signals rfl⟩
    · rename_i busy
      have setBitAlready : r.locks.getLsbD x = true := by simp [agree.1, busy]
      exact ⟨retained locks lt setBitAlready rfl, unchanged signals rfl⟩
  case release x _ =>
    split at step <;> cases step
    rename_i holds
    have owns := List.contains_iff_mem.mp holds
    refine ⟨released locks lt unique (List.mem_append_left _ owns) ?_, unchanged signals rfl⟩
    exact (List.erase_append_left _ owns).symm
  case publish =>
    cases step
    exact ⟨unchanged locks rfl, inserted signals lt rfl⟩
  all_goals
    (try split at step)
    all_goals cases step
    all_goals exact ⟨unchanged locks rfl, unchanged signals rfl⟩

#print axioms initial_agrees
#print axioms preserve
end Omega.Synchronization.Coop
