import Init
import Std.Tactic

namespace OmegaProofs.Universe

inductive Level where
  | constant (n : Nat)
  | parameter (i : Nat)
  | successor (inner : Level)
  | maximum (left right : Level)
deriving Repr

def denote (ρ : Nat → Nat) : Level → Nat
  | .constant n => n
  | .parameter i => ρ i
  | .successor e => denote ρ e + 1
  | .maximum l r => max (denote ρ l) (denote ρ r)

abbrev Offsets := List (Nat × Nat)

structure Form where
  constant : Nat
  offsets : Offsets
deriving DecidableEq

-- The Rust BTreeMap keeps one maximum offset per key in key order.
def record (i k : Nat) : Offsets → Offsets
  | [] => [(i, k)]
  | (j, v) :: tail =>
    if i < j then (i, k) :: (j, v) :: tail
    else if i = j then (j, max k v) :: tail
    else (j, v) :: record i k tail

def offsetValue (ρ : Nat → Nat) : Offsets → Nat
  | [] => 0
  | (i, k) :: tail => max (ρ i + k) (offsetValue ρ tail)

def value (ρ : Nat → Nat) (f : Form) := max f.constant (offsetValue ρ f.offsets)

private theorem record_value (ρ : Nat → Nat) (i k : Nat) (xs : Offsets) :
    offsetValue ρ (record i k xs) = max (ρ i + k) (offsetValue ρ xs) := by
  induction xs with
  | nil => simp [record, offsetValue]
  | cons p xs ih =>
    obtain ⟨j, v⟩ := p
    by_cases h : i < j
    · simp [record, h, offsetValue]
    · by_cases he : i = j
      · subst j
        simp [record, offsetValue]
        omega
      · simp [record, h, he, offsetValue, ih]
        omega

-- Recursive calls visit leaves in the order of Rust's current node and stack.
def collect : Level → Nat → Form → Form
  | .constant n, k, f => {f with constant := max f.constant (n + k)}
  | .parameter i, k, f => ⟨max f.constant k, record i k f.offsets⟩
  | .successor e, k, f => collect e (k + 1) f
  | .maximum l r, k, f => collect r k (collect l k f)

theorem collect_preserves (ρ : Nat → Nat) (e : Level) (k : Nat) (f : Form) :
    value ρ (collect e k f) = max (value ρ f) (denote ρ e + k) := by
  induction e generalizing f k with
  | constant => simp [collect, value, denote]; omega
  | parameter => simp [collect, value, denote, record_value]; omega
  | successor e ih => rw [collect, ih]; simp [denote]; omega
  | maximum l r il ir => rw [collect, ir, il]; simp [denote]

def largestOffset := offsetValue (fun _ => 0)

private theorem largest_le (ρ : Nat → Nat) (xs : Offsets) :
    largestOffset xs ≤ offsetValue ρ xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih =>
    obtain ⟨i, k⟩ := p
    change max (0 + k) (largestOffset xs) ≤ max (ρ i + k) (offsetValue ρ xs)
    omega

def absorb (f : Form) : Form :=
  if !f.offsets.isEmpty && decide (f.constant ≤ largestOffset f.offsets)
  then {f with constant := 0} else f

private theorem absorb_preserves (ρ : Nat → Nat) (f : Form) :
    value ρ (absorb f) = value ρ f := by
  unfold absorb
  split
  · rename_i h
    have hc : f.constant ≤ largestOffset f.offsets := by simpa using (Bool.and_eq_true_iff.mp h).2
    have hm := largest_le ρ f.offsets
    simp [value]
    omega
  · rfl

def normalize (e : Level) := absorb (collect e 0 ⟨0, []⟩)

theorem normalize_preserves (ρ : Nat → Nat) (e : Level) :
    value ρ (normalize e) = denote ρ e := by
  rw [normalize, absorb_preserves, collect_preserves]
  simp [value, offsetValue]

-- The first work item represents Rust's current node. The rest represent its
-- pending vector in pop order. A leaf pops; a maximum saves the right branch.
abbrev Work := List (Level × Nat)
abbrev State := Work × Form

inductive Step : State → State → Prop where
  | constant : Step (((.constant n, k) :: w), f)
      (w, { f with constant := max f.constant (n + k) })
  | parameter : Step (((.parameter i, k) :: w), f)
      (w, ⟨max f.constant k, record i k f.offsets⟩)
  | successor : Step (((.successor e, k) :: w), f) (((e, k + 1) :: w), f)
  | maximum : Step (((.maximum l r, k) :: w), f) (((l, k) :: (r, k) :: w), f)

inductive Run : State → State → Prop where
  | stop : Run s s
  | next : Step s t → Run t u → Run s u

private theorem Run.trans (h : Run s t) (k : Run t u) : Run s u := by
  induction h with
  | stop => exact k
  | next hs _ ih => exact .next hs (ih k)

theorem traversal_terminates (e : Level) (k : Nat) (w : Work) (f : Form) :
    Run ((e, k) :: w, f) (w, collect e k f) := by
  induction e generalizing k w f with
  | constant _ => exact .next .constant .stop
  | parameter _ => exact .next .parameter .stop
  | successor _ ih => exact .next .successor (ih _ _ _)
  | maximum _ _ il ir => exact .next .maximum ((il _ _ _).trans (ir _ _ _))

private def finish : Work → Form → Form
  | [], f => f
  | (e, k) :: w, f => finish w (collect e k f)

private theorem step_finish (h : Step s t) : finish s.1 s.2 = finish t.1 t.2 := by
  cases h <;> rfl

private theorem run_finish (h : Run s t) : finish s.1 s.2 = finish t.1 t.2 := by
  induction h with
  | stop => rfl
  | next h _ ih => exact (step_finish h).trans ih

theorem loop_result_sound (e : Level) (f : Form) (ρ : Nat → Nat)
    (h : Run ([(e, 0)], ⟨0, []⟩) ([], f)) : value ρ (absorb f) = denote ρ e := by
  have eq : collect e 0 ⟨0, []⟩ = f := run_finish h
  rw [← eq]
  exact normalize_preserves ρ e

def levelsEqual (l r : Level) := decide (normalize l = normalize r)

theorem levelsEqual_sound (l r : Level) (h : levelsEqual l r = true) (ρ : Nat → Nat) :
    denote ρ l = denote ρ r := by
  have he : normalize l = normalize r := of_decide_eq_true h
  rw [← normalize_preserves ρ l, ← normalize_preserves ρ r, he]

#print axioms normalize_preserves
#print axioms traversal_terminates
#print axioms loop_result_sound
#print axioms levelsEqual_sound

-- A normal form denotes a constant floor and one affine term per parameter.
-- An offset on the left must be dominated by the *same* parameter on the right.
def formLeq (l r : Form) : Bool :=
  decide (value (fun _ => 0) l ≤ value (fun _ => 0) r) &&
    l.offsets.all fun a => r.offsets.any fun b => decide (a.1 = b.1 ∧ a.2 ≤ b.2)

private theorem entry_le_value (ρ : Nat → Nat) (xs : Offsets) (a : Nat × Nat)
    (h : a ∈ xs) : ρ a.1 + a.2 ≤ offsetValue ρ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

private theorem entries_bounded (ρ : Nat → Nat) (xs : Offsets) (bound : Nat)
    (h : ∀ a ∈ xs, ρ a.1 + a.2 ≤ bound) : offsetValue ρ xs ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    exact Nat.max_le.mpr ⟨h a (.head _), ih (fun b hb => h b (.tail _ hb))⟩

theorem formLeq_sound (l r : Form) (h : formLeq l r = true) (ρ : Nat → Nat) :
    value ρ l ≤ value ρ r := by
  obtain ⟨floor, offsets⟩ := Bool.and_eq_true_iff.mp h
  have floor' := of_decide_eq_true floor
  have rightFloor := largest_le ρ r.offsets
  change offsetValue (fun _ => 0) r.offsets ≤ offsetValue ρ r.offsets at rightFloor
  apply Nat.max_le.mpr
  constructor
  · unfold value at floor' ⊢
    omega
  · apply entries_bounded
    intro a ha
    obtain ⟨b, hb, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp offsets a ha)
    obtain ⟨key, off⟩ := of_decide_eq_true he
    have bound := entry_le_value ρ r.offsets b hb
    rw [key]
    unfold value
    omega

theorem levelLeq_sound (l r : Level) (h : formLeq (normalize l) (normalize r) = true)
    (ρ : Nat → Nat) : denote ρ l ≤ denote ρ r := by
  simpa only [normalize_preserves] using formLeq_sound _ _ h ρ

#print axioms levelLeq_sound

private def pairs (xs ys : List Level) : List Level :=
  xs.flatMap fun x => ys.map (Level.maximum x)

-- All syntax trees through four constructors over constants 0,1 and parameters 0,1.
-- Additional inputs exercise large constants, parameter indices and offset absorption.
def comparisonInputs : List Level := Id.run do
  let one := [Level.constant 0, .constant 1, .parameter 0, .parameter 1]
  let two := one.map Level.successor
  let three := two.map Level.successor ++ pairs one one
  let four := three.map Level.successor ++ pairs one two ++ pairs two one
  let top := 4294967295
  let p := Level.parameter top
  let c := Level.constant top
  return one ++ two ++ three ++ four ++
    [p, c, .successor c, .maximum p c, .maximum c p,
     .maximum (.successor p) (.constant 1), .successor p,
     .successor (.maximum p c), .maximum (.successor p) (.successor c)]

private def encodeLevel : Level → String
  | .constant n => "c" ++ toString n
  | .parameter i => "p" ++ toString i
  | .successor e => encodeLevel e ++ " s"
  | .maximum l r => encodeLevel l ++ " " ++ encodeLevel r ++ " m"

def writeComparisons (path : System.FilePath) : IO Unit := do
  let terms := comparisonInputs
  IO.FS.withFile path .write fun file => do
    for x in terms do
      let row := String.ofList (terms.map fun y => if levelsEqual x y then '1' else '0')
      file.putStrLn (encodeLevel x ++ "\t" ++ row)

end OmegaProofs.Universe

def main : List String → IO Unit
  | [path] => OmegaProofs.Universe.writeComparisons path
  | _ => throw (IO.userError "supply the path for the comparison matrix")
