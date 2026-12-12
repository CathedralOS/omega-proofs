import PsiGuardInventory
import PsiIsolation
import PsiCompilerSafety

namespace Omega.Synchronization.Compiler
open Psi

-- The count is a one-based inclusive live prefix. Flags, plans, masks
-- and exact progress snapshots never hide an instruction from this scan.
def ordinary (tag : Nat → UInt8) : Nat → Bool
  | 0 => true
  | i+1 =>
    if i+1 ≥ 1024 then false
    else if 170 ≤ tag (i+1) ∧ tag (i+1) ≤ 176 then false
    else ordinary tag i

theorem ordinary_exact (tag : Nat → UInt8) (n : Nat) :
    ordinary tag n = true ↔ n < 1024 ∧
      ∀ i, 1 ≤ i → i ≤ n → ¬ (170 ≤ tag i ∧ tag i ≤ 176) := by
  induction n with
  | zero => exact ⟨fun _ => ⟨by decide, fun i lo hi => by omega⟩, fun _ => rfl⟩
  | succ n ih =>
    rw [ordinary]
    split
    · simp; omega
    split
    · exact ⟨by simp, fun h => False.elim (h.2 (n+1) (by omega) (Nat.le_refl _) (by assumption))⟩
    rw [ih]
    constructor
    · rintro ⟨_, safe⟩
      refine ⟨by omega, fun i lo hi => ?_⟩
      by_cases last : i = n+1
      · subst i; assumption
      exact safe i lo (by omega)
    · exact fun h => ⟨by omega, fun i lo hi => h.2 i lo (by omega)⟩

-- Other conditions in the target and body verdicts are unconstrained.
def target (tag : Nat → UInt8) (count : UInt64) (other : Bool) : Bool :=
  ordinary tag count.toNat && other

theorem target_exclusion {tag count other} (accepted : target tag count other = true)
    (i : Nat) (live : 1 ≤ i ∧ i ≤ count.toNat) :
    ¬ (170 ≤ tag i ∧ tag i ≤ 176) :=
  ((ordinary_exact tag _).mp (Bool.and_eq_true _ _ |>.mp accepted).1).2 i live.1 live.2

#print axioms ordinary_exact
#print axioms target_exclusion


theorem file_isolation {p : OmegaProgram} {e : Compiler.Executable}
    (ok : CompilesSuccessfully p e) :
    ¬ V3.RustHeader e.file ∧ ∀ m, ¬ V3.RawHeader e.file m := by
  obtain ⟨_, a, loaded, _⟩ := compilation_admitted ok
  obtain ⟨_, _, _, _, _, same, _⟩ := load_exact loaded
  rw [same]
  simp [V3.RustHeader, V3.RawHeader, envelope]

#print axioms file_isolation

end Omega.Synchronization.Compiler
