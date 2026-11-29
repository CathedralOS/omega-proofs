module

public import Mathlib.Data.Nat.Dist
import all Mathlib.Data.Nat.Dist
import Lean

public section

namespace OmegaProofs.PrivateDistance

theorem dist_add_add_left : ∀ (k n m : Nat), k + n - (k + m) + (k + m - (k + n)) = n - m + (m - n) :=
  @Nat.dist_add_add_left._proof_1_1

theorem dist_add_add_right : ∀ (n k m : Nat), n + k - (m + k) + (m + k - (n + k)) = n - m + (m - n) :=
  @Nat.dist_add_add_right._proof_1_1

theorem dist_eq_intro : ∀ {n m k l : Nat}, n + m = k + l → n - k + (k - n) = l - m + (m - l) :=
  @Nat.dist_eq_intro._proof_1_1

theorem dist_eq_sub_of_le : ∀ {n m : Nat}, n ≤ m → n - m + (m - n) = m - n :=
  @Nat.dist_eq_sub_of_le._proof_1_1

theorem dist_eq_sub_of_le_right : ∀ {n m : Nat}, m ≤ n → n - m + (m - n) = n - m :=
  @Nat.dist_eq_sub_of_le_right._proof_1_1

theorem dist_eq_zero : ∀ {n m : Nat}, n = m → n - m + (m - n) = 0 :=
  @Nat.dist_eq_zero._proof_1_1

theorem dist_succ_succ : ∀ {i j : Nat}, i.succ - j.succ + (j.succ - i.succ) = i - j + (j - i) :=
  @Nat.dist_succ_succ._proof_1_1

theorem dist_zero_left : ∀ (n : Nat), 0 - n + (n - 0) = n :=
  @Nat.dist_zero_left._proof_1_1

theorem dist_zero_right : ∀ (n : Nat), n - 0 + (0 - n) = n :=
  @Nat.dist_zero_right._proof_1_1

theorem dist_tri_left : ∀ (n m : Nat), m ≤ n - m + (m - n) + n :=
  @Nat.dist_tri_left._proof_1_1

theorem dist_tri_right : ∀ (n m : Nat), m ≤ n + (n - m + (m - n)) :=
  @Nat.dist_tri_right._proof_1_1

theorem dist_tri_left_prime : ∀ (n m : Nat), n ≤ n - m + (m - n) + m :=
  @Nat.dist_tri_left'._proof_1_1

theorem dist_tri_right_prime : ∀ (n m : Nat), n ≤ m + (n - m + (m - n)) :=
  @Nat.dist_tri_right'._proof_1_1

theorem eq_of_dist_eq_zero : ∀ {n m : Nat}, n - m + (m - n) = 0 → n = m :=
  @Nat.eq_of_dist_eq_zero._proof_1_1

theorem triangle_inequality : ∀ (n m k : Nat), n - k + (k - n) ≤ n - m + (m - n) + (m - k + (k - m)) :=
  @Nat.dist.triangle_inequality._proof_1_1

theorem dist_pos_of_ne : ∀ {i j : Nat}, i ≠ j → 0 < i - j + (j - i) :=
  @Nat.dist_pos_of_ne._proof_1_1

-- Verify that each wrapper refers directly to the private kernel constant in this module.
open Lean Elab Command in
run_elab
  let prefixName := Name.num `_private.Mathlib.Data.Nat.Dist 0
  for (wrapper, target) in [
    (`OmegaProofs.PrivateDistance.dist_add_add_left, `Nat.dist_add_add_left._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_add_add_right, `Nat.dist_add_add_right._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_eq_intro, `Nat.dist_eq_intro._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_eq_sub_of_le, `Nat.dist_eq_sub_of_le._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_eq_sub_of_le_right, `Nat.dist_eq_sub_of_le_right._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_eq_zero, `Nat.dist_eq_zero._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_succ_succ, `Nat.dist_succ_succ._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_zero_left, `Nat.dist_zero_left._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_zero_right, `Nat.dist_zero_right._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_tri_left, `Nat.dist_tri_left._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_tri_right, `Nat.dist_tri_right._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_tri_left_prime, `Nat.dist_tri_left'._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_tri_right_prime, `Nat.dist_tri_right'._proof_1_1),
    (`OmegaProofs.PrivateDistance.eq_of_dist_eq_zero, `Nat.eq_of_dist_eq_zero._proof_1_1),
    (`OmegaProofs.PrivateDistance.triangle_inequality, `Nat.dist.triangle_inequality._proof_1_1),
    (`OmegaProofs.PrivateDistance.dist_pos_of_ne, `Nat.dist_pos_of_ne._proof_1_1)] do
    let .thmInfo info ← getConstInfo wrapper | throwError "expected a theorem at {wrapper}"
    let expected := prefixName ++ target
    unless info.value == Lean.mkConst expected do throwError "{wrapper} does not directly cite {expected}"

#print axioms dist_add_add_left
#print axioms dist_add_add_right
#print axioms dist_eq_intro
#print axioms dist_eq_sub_of_le
#print axioms dist_eq_sub_of_le_right
#print axioms dist_eq_zero
#print axioms dist_succ_succ
#print axioms dist_zero_left
#print axioms dist_zero_right
#print axioms dist_tri_left
#print axioms dist_tri_right
#print axioms dist_tri_left_prime
#print axioms dist_tri_right_prime
#print axioms eq_of_dist_eq_zero
#print axioms triangle_inequality
#print axioms dist_pos_of_ne

end OmegaProofs.PrivateDistance
