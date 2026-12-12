namespace Omega.Synchronization.Atomic

abbrev Code := BitVec 8
abbrev Word := BitVec 64

def reads (op : Code) : Bool := op == 71 || op == 73 || op == 74 || op == 75

def event (imm : Word) : Word := (imm >>> 8) &&& 15

def observes (tag : Code) (imm : Word) : Bool :=
  tag == 93 && event imm != 2

def packed (op : Code) (address imm : Word) : Word :=
  if op == 71 then address ||| ((1 : Word) <<< 8) ||| (imm &&& 255)
  else if op == 72 then address ||| ((2 : Word) <<< 8) ||| (imm &&& 255)
  else if op == 73 then address ||| ((4 : Word) <<< 8) ||| (imm &&& 255)
  else if op == 74 then
    let failure := (imm >>> 4) &&& 15
    let success := imm &&& 255
    address ||| (if success == 255 then ((5 : Word) <<< 8) ||| 255
      else ((5 : Word) <<< 8) ||| ((failure &&& 15) <<< 12) ||| (success &&& 15))
  else
    let operation := (imm >>> 4) &&& 15
    let order := imm &&& 15
    address ||| ((3 : Word) <<< 8) ||| ((operation &&& 15) <<< 12) ||| (order &&& 255)

private theorem event_or (a b : Word) : event (a ||| b) = event a ||| event b := by
  simp only [event, BitVec.ushiftRight_or_distrib, BitVec.and_or_distrib_right]

private theorem event_low (a mask : Word) (low : mask >>> 8 = 0) : event (a &&& mask) = 0 := by
  simp [event, BitVec.ushiftRight_and_distrib, low]

private theorem event_high (a : Word) : event (a <<< 12) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have masked : (15 : Word).getLsbD i = decide (i < 4) := by
    have h : (15 : Word) = (BitVec.allOnes 4).setWidth 64 := by decide
    rw [h]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  simp only [event, BitVec.getLsbD_and, masked, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  by_cases small : i < 4
  · simp [show 8 + i < 12 by omega]
  · simp [small]

theorem read_preserved (op : Code) (address imm : Word)
    (valid : 71 ≤ op ∧ op ≤ 75) (mode : address = 0 ∨ address = 65536 ∨ address = 131072) :
    observes 93 (packed op address imm) = reads op := by
  have addr : event address = 0 := by rcases mode with rfl | rfl | rfl <;> rfl
  have byte (a : Word) : event (a &&& 255#64) = 0 := event_low a _ rfl
  have nibble (a : Word) : event (a &&& 15#64) = 0 := event_low a _ rfl
  have cases : op = 71 ∨ op = 72 ∨ op = 73 ∨ op = 74 ∨ op = 75 := by
    simp only [BitVec.le_def, ← BitVec.toNat_inj] at valid ⊢
    simp at valid ⊢
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [packed, observes, reads]
  all_goals try split
  all_goals simp only [event_or, addr, byte, nibble, event_high] <;> decide

-- Instruction indices begin at one. A zero result means that there
-- was no live observation, even if a lowering hint was absent.
def scan (read call : Nat → Bool) : Nat → Nat → Bool → Nat × Bool
  | 0, first, calls => (first, calls)
  | n+1, first, calls =>
    scan read call n (if read (n+1) then n+1 else first) (calls || call (n+1))

theorem scan_covers (read call : Nat → Bool) (n first : Nat) (calls : Bool) :
    ((scan read call n first calls).1 = 0 ↔
      first = 0 ∧ ∀ i, 0 < i → i ≤ n → read i = false) ∧
    ((scan read call n first calls).2 = false ↔
      calls = false ∧ ∀ i, 0 < i → i ≤ n → call i = false) := by
  induction n generalizing first calls with
  | zero => simp [scan] <;> grind
  | succ n ih =>
    have last (p : Nat → Bool) :
        (∀ i, 0 < i → i ≤ n+1 → p i = false) ↔
        p (n+1) = false ∧ ∀ i, 0 < i → i ≤ n → p i = false := by
      constructor
      · exact fun h => ⟨h _ (by omega) (by omega), fun i pos le => h i pos (by omega)⟩
      · rintro ⟨h, rest⟩ i pos bound
        by_cases eq : i = n+1
        · exact eq.symm ▸ h
        · exact rest i pos (by omega)
    rw [scan, (ih _ _).1, (ih _ _).2, last read, last call]
    cases read (n+1) <;> simp [and_assoc]

end Omega.Synchronization.Atomic
#print axioms Omega.Synchronization.Atomic.read_preserved
#print axioms Omega.Synchronization.Atomic.scan_covers
