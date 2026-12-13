import Wire

namespace Omega.Synchronization.Psi.RawGuard

-- A source projection of Omega's one-based PsiModule. Functions model
-- array slots, including arbitrary stale data outside the live prefix.
structure Table where
  first : Nat → UInt64
  count : Nat → UInt64

structure Module where
  ok : Bool
  entryMatches : Bool
  machines : UInt64
  blocks : UInt64
  ops : UInt64
  machine : Table
  block : Table
  tag : Nat → UInt8
  valid : UInt8 → Bool

def sync (t : UInt8) := decide (t ≥ 188) && decide (t ≤ 191)

def spans (table : Table) (live : UInt64) : Nat → Bool
  | 0 => true
  | n+1 => if !Wire.liveSpan (table.first (n+1)) (table.count (n+1)) live then false
           else spans table live n

def scan (m : Module) : Nat → UInt16
  | 0 => 143
  | n+1 =>
    if sync (m.tag (n+1)) then 144
    else if !m.valid (m.tag (n+1)) then 0
    else scan m n

def vocabulary (m : Module) : UInt16 :=
  if m.ops ≥ 4096 then 0 else scan m m.ops.toNat

def liveLayout (m : Module) :=
  decide (m.ops < 4096) && decide (m.blocks < 2048) && decide (m.machines < 2048) &&
    spans m.machine m.blocks m.machines.toNat && spans m.block m.ops m.blocks.toNat

def ordinary (m : Module) :=
  m.ok && liveLayout m && m.entryMatches && vocabulary m == 143

-- Opaque conditions are arbitrary. Even a permissive observation
-- analysis or a forged resume state cannot override this gate.
def bounded (m : Module) (observes analyze : Bool) : Bool :=
  if decide (m.ops ≥ 4096) || !ordinary m then false
  else if !observes then true else analyze

def plain (m : Module) (i : Nat) : Prop :=
  0 < i ∧ i ≤ m.ops.toNat ∧ m.valid (m.tag i) = true ∧ sync (m.tag i) = false

theorem scan_exact (m : Module) (n : Nat) :
    scan m n = 143 ↔ ∀ i, 0 < i → i ≤ n →
      m.valid (m.tag i) = true ∧ sync (m.tag i) = false := by
  induction n with
  | zero => simp [scan]; intros; omega
  | succ n ih =>
    rw [scan]
    constructor
    · intro h
      split at h
      · contradiction
      next noSync =>
        split at h
        · contradiction
        next valid =>
          intro i lo hi
          by_cases last : i = n + 1
          · subst i
            simp_all
          exact ih.mp h i lo (by omega)
    · intro all
      obtain ⟨ok, clear⟩ := all (n+1) (by omega) (by omega)
      simp [ok, clear, ih]
      exact fun i lo hi => all i lo (by omega)

theorem ordinary_live {m : Module} (h : ordinary m = true) {i : Nat}
    (lo : 0 < i) (hi : i ≤ m.ops.toNat) : plain m i := by
  simp only [ordinary, Bool.and_eq_true, beq_iff_eq, vocabulary] at h
  split at h
  · simp at h
  exact ⟨lo, hi, (scan_exact _ _).mp h.2 i lo hi⟩

private theorem in_span {t : Table} {live : UInt64} {n i : Nat}
    (ok : spans t live n = true) (lo : 0 < i) (hi : i ≤ n) :
    Wire.liveSpan (t.first i) (t.count i) live = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp [spans] at ok
    by_cases last : i = n+1
    · subst i; exact ok.1
    exact ih ok.2 (by omega)

-- Resumes may provide any block slot. The immutable table, not the
-- suspended state, establishes the live operation range.
theorem resumed_plain {m : Module} (h : ordinary m = true)
    {i pc : Nat} (lo : 0 < i) (hi : i ≤ m.blocks.toNat)
    (op : pc < (m.block.count i).toNat) :
    plain m ((m.block.first i).toNat + pc) := by
  have layout := h
  simp only [ordinary, Bool.and_eq_true, liveLayout] at layout
  obtain ⟨pos, live⟩ := Wire.dispatched_live (in_span layout.1.1.2.2 lo hi) op
  exact ordinary_live h pos live

-- Compose both table lookups. Empty spans have no offsets. The UInt64
-- subtraction in liveSpan is justified by Wire.dispatched_live.
theorem dispatch_plain {m : Module} (h : ordinary m = true)
    {i b pc : Nat} (lo : 0 < i) (hi : i ≤ m.machines.toNat)
    (block : b < (m.machine.count i).toNat)
    (op : pc < (m.block.count ((m.machine.first i).toNat + b)).toNat) :
    plain m ((m.block.first ((m.machine.first i).toNat + b)).toNat + pc) := by
  have layout := h
  simp only [ordinary, Bool.and_eq_true] at layout
  have layout := layout.1.1.2
  simp only [liveLayout, Bool.and_eq_true] at layout
  obtain ⟨pos, live⟩ := Wire.dispatched_live (in_span layout.1.2 lo hi) block
  exact resumed_plain h pos live op

theorem bounded_ordinary {m : Module} {observes analyze : Bool}
    (h : bounded m observes analyze = true) : ordinary m = true := by
  by_cases ok : ordinary m = true
  · exact ok
  simp [bounded, ok] at h

theorem sync_refused {m : Module} {i : Nat} (lo : 0 < i) (hi : i ≤ m.ops.toNat)
    (op : sync (m.tag i) = true) : ordinary m = false := by
  cases ok : ordinary m with
  | false => rfl
  | true => exact absurd op (by simp [(ordinary_live ok lo hi).2.2.2])

-- Each route retains its polarity. A successful nested provider request
-- or delegation requires the guarded callee to have succeeded. Additional
-- checks can deny a request, so their conjunction is left arbitrary.
inductive Gate where
  | launch | untilHost | buildStep | resume | provider | indexed | leaf

def gate (m : Module) (other build observes analyze : Bool) (i : Nat) : Gate → Bool
  | .launch => other && bounded m observes analyze
  | .untilHost => !build && ordinary m
  | .buildStep => (build && m.ok) && ordinary m
  | .resume => other && ordinary m
  | .provider | .indexed =>
    other && decide (i > 0) && decide (i ≤ m.ops.toNat) && ordinary m
  | .leaf => !(i == 0 || decide (i > m.ops.toNat) || !ordinary m)

theorem gate_ordinary {m : Module} {p build obs analysis : Bool} {i : Nat} {g : Gate}
    (h : gate m p build obs analysis i g = true) : ordinary m = true := by
  cases g with
  | launch => simp only [gate, Bool.and_eq_true] at h; exact bounded_ordinary h.2
  | _ => cases ok : ordinary m <;> simp [gate, ok] at *

theorem leaf_plain {m : Module} {p build obs analysis : Bool} {i : Nat}
    (h : gate m p build obs analysis i .leaf = true) : plain m i := by
  have ok := gate_ordinary h
  simp [gate] at h
  exact ordinary_live ok (by omega) (by omega)

-- All four modes enter the same loop. The caller chooses the frame on
-- resume, and the preceding operation may change it on every iteration.
-- Quantification over every slot and PC avoids assuming frame provenance.
inductive Mode where
  | application | host | buildRequests | buildPlan

def resumeGate (m : Module) (build : Bool) (mode : Mode) :=
  let accepted := match mode with
    | .buildRequests => build && m.ok
    | _ => !build
  accepted && ordinary m

def fetch (m : Module) (slot pc : Nat) : Option Nat :=
  if 0 < slot ∧ slot ≤ m.blocks.toNat ∧ slot < 2048 ∧ pc ≤ (m.block.count slot).toNat then
    let first := (m.block.first slot).toNat
    if pc < (m.block.count slot).toNat ∧ first < 4096 ∧ pc < 4096 - first
    then some (first + pc) else none
  else none

theorem loop_plain {m : Module} {build : Bool} {mode : Mode}
    (entered : resumeGate m build mode = true) {slot pc index : Nat}
    (got : fetch m slot pc = some index) :
    index < 4096 ∧ plain m index := by
  simp only [resumeGate, Bool.and_eq_true] at entered
  unfold fetch at got
  split at got
  · rename_i ok
    simp only at got
    split at got
    · rename_i live
      cases got
      exact ⟨by omega, resumed_plain entered.2 ok.1 ok.2.1 live.1⟩
    contradiction
  contradiction

#print axioms loop_plain
#print axioms resumed_plain
#print axioms gate_ordinary
#print axioms leaf_plain
#print axioms scan_exact
#print axioms ordinary_live
#print axioms dispatch_plain
#print axioms bounded_ordinary
#print axioms sync_refused
end Omega.Synchronization.Psi.RawGuard
