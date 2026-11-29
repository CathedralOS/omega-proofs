module

public import Mathlib.Data.Int.NatAbs
import all Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Dist
import Lean

public section

namespace OmegaProofs.IntNatAbs

theorem homApply (z : ℤ) : Int.natAbsHom z = z.natAbs := Int.natAbsHom_apply z
theorem ofGe {a b : ℕ} (h : b ≤ a) : (↑a - ↑b : ℤ).natAbs = a - b :=
  Int.natAbs_natCast_sub_natCast_of_ge h
theorem ofLe {a b : ℕ} (h : a ≤ b) : (↑a - ↑b : ℤ).natAbs = b - a :=
  Int.natAbs_natCast_sub_natCast_of_le h

theorem privateGe : ∀ {a b : ℕ}, b ≤ a → (↑a - ↑b : ℤ).natAbs = a - b :=
  @Int.natAbs_natCast_sub_natCast_of_ge._proof_1_1
theorem privateLe : ∀ {a b : ℕ}, a ≤ b → (↑a - ↑b : ℤ).natAbs = b - a :=
  @Int.natAbs_natCast_sub_natCast_of_le._proof_1_1

open Lean Elab Command in
run_elab
  let prefixName := Name.num `_private.Mathlib.Data.Int.NatAbs 0
  for (wrapper, target) in [
    (`OmegaProofs.IntNatAbs.privateGe, `Int.natAbs_natCast_sub_natCast_of_ge._proof_1_1),
    (`OmegaProofs.IntNatAbs.privateLe, `Int.natAbs_natCast_sub_natCast_of_le._proof_1_1)] do
    let .thmInfo info ← getConstInfo wrapper | throwError "expected a theorem at {wrapper}"
    let expected := prefixName ++ target
    unless info.value == Lean.mkConst expected do throwError "{wrapper} does not directly cite {expected}"

-- All integers occur as differences. Equivalent choices of representatives give the same absolute value.
private theorem representatives (z : ℤ) : ∃ a b : ℕ, z = (a : ℤ) - b := by
  cases z with
  | ofNat n => exact ⟨n, 0, by simp⟩
  | negSucc n => exact ⟨0, n + 1, by omega⟩

private theorem absoluteValue (a b : ℕ) : (↑a - ↑b : ℤ).natAbs = Nat.dist a b := by
  unfold Nat.dist
  lia

example (a b c d : ℕ) : (a : ℤ) - b = (c : ℤ) - d ↔ a + d = c + b := by omega

example (a b c d : ℕ) (h : (a : ℤ) - b = (c : ℤ) - d) : Nat.dist a b = Nat.dist c d := by
  rw [← absoluteValue, ← absoluteValue, h]

example : (∀ z : ℤ, Int.natAbsHom z = z.natAbs) ↔
    ∀ a b : ℕ, Int.natAbsHom ((a : ℤ) - b) = Nat.dist a b := by
  constructor
  · intro h a b
    rw [h, absoluteValue]
  · intro h z
    obtain ⟨a, b, rfl⟩ := representatives z
    rw [h, absoluteValue]

example (a b : ℕ) : a - b = 0 ↔ a ≤ b := Nat.sub_eq_zero_iff_le

#print axioms homApply
#print axioms ofGe
#print axioms ofLe
#print axioms privateGe
#print axioms privateLe

end OmegaProofs.IntNatAbs
