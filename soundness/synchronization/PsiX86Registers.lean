import PsiProduction

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

structure Regs where
  locks : BitVec 32
  signals : BitVec 32

def view (r : Regs) : Flags := ⟨r.locks.getLsbD, r.signals.getLsbD⟩

def setBit (v : BitVec 32) (i : Nat) : BitVec 32 := v ||| (1#32 <<< i)

def clearBit (v : BitVec 32) (i : Nat) : BitVec 32 := v &&& ~~~(1#32 <<< i)

def write (r : Regs) : Op → Regs
  | .acquire x => { r with locks := setBit r.locks x }
  | .release x => { r with locks := clearBit r.locks x }
  | .publish x => { r with signals := setBit r.signals x }
  | .wait _ => r

def ready (r : Regs) : Op → Bool
  | .acquire x => !r.locks.getLsbD x
  | .release x => r.locks.getLsbD x
  | .publish _ => true
  | .wait x => r.signals.getLsbD x

-- The correspondence covers every observable index, including reads
-- beyond the register width. Only a written operand must fit.
private theorem mask_read {i : Nat} (bound : i < 32) (j : Nat) :
    (1#32 <<< i).getLsbD j = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.getLsbD_shiftLeft]
  omega

private theorem set_read {i : Nat} (bound : i < 32) (v : BitVec 32) (j : Nat) :
    (setBit v i).getLsbD j = (decide (i = j) || v.getLsbD j) := by
  simp only [setBit, BitVec.getLsbD_or, mask_read bound, Bool.or_comm]

private theorem clear_read {i : Nat} (bound : i < 32) (v : BitVec 32) (j : Nat) :
    (clearBit v i).getLsbD j = (!decide (i = j) && v.getLsbD j) := by
  by_cases within : j < 32
  · simp only [clearBit, BitVec.getLsbD_and, BitVec.getLsbD_not, mask_read bound]
    simp [within, Bool.and_comm]
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt within)]

theorem bit_step (r : Regs) (op : Op) (bound : operand op < 32) :
    flagStep (view r) op = if ready r op then some (view (write r op)) else none := by
  cases op <;> simp only [operand] at bound <;>
    simp [flagStep, view, ready, write, wireTag, operand, permitted,
      funext (set_read bound r.locks), funext (set_read bound r.signals),
      funext (clear_read bound r.locks)] <;> rfl

theorem zero_view : view ⟨0, 0⟩ = emptyFlags := by
  simp [view, emptyFlags, funext_iff]

#print axioms bit_step
#print axioms zero_view

end Omega.Synchronization.X64
