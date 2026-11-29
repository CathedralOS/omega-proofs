import Mathlib.Data.Nat.Factorial.SuperFactorial

namespace OmegaProofs.SuperFactorial

open Finset

theorem factorialZeroEquation : Nat.factorial 0 = 1 := Nat.factorial.eq_1
theorem factorialSuccEquation (n : Nat) : Nat.factorial n.succ = n.succ * Nat.factorial n :=
  Nat.factorial.eq_2 n

theorem zeroEquation : Nat.superFactorial 0 = 1 := Nat.superFactorial.eq_1
theorem succEquation (n : Nat) :
    Nat.superFactorial n.succ = Nat.factorial n.succ * Nat.superFactorial n := Nat.superFactorial.eq_2 n

theorem atZero : Nat.superFactorial 0 = 1 := Nat.superFactorial_zero
theorem atOne : Nat.superFactorial 1 = 1 := Nat.superFactorial_one
theorem atTwo : Nat.superFactorial 2 = 2 := Nat.superFactorial_two

theorem atSucc (n : Nat) :
    Nat.superFactorial n.succ = Nat.factorial (n + 1) * Nat.superFactorial n :=
  Nat.superFactorial_succ n

theorem prodIcc (n : Nat) : (∏ x ∈ Icc 1 n, Nat.factorial x) = Nat.superFactorial n :=
  Nat.prod_Icc_factorial n
theorem prodRangeSuccFactorial (n : Nat) :
    (∏ x ∈ range (n + 1), Nat.factorial x) = Nat.superFactorial n :=
  Nat.prod_range_succ_factorial n
theorem prodRangeFactorialSucc (n : Nat) :
    (∏ x ∈ range n, Nat.factorial (x + 1)) = Nat.superFactorial n :=
  Nat.prod_range_factorial_succ n

theorem atTwoMul (n : Nat) :
    Nat.superFactorial (2 * n) = (∏ i ∈ range n, Nat.factorial (2 * i + 1)) ^ 2 * 2 ^ n * Nat.factorial n :=
  Nat.superFactorial_two_mul n

theorem atFourMul (n : Nat) :
    Nat.superFactorial (4 * n) = ((∏ i ∈ range (2 * n), Nat.factorial (2 * i + 1)) * 2 ^ n) ^ 2 *
      Nat.factorial (2 * n) := Nat.superFactorial_four_mul n

-- The source folds the finite products from their smallest to their largest index.
private def rangeProduct (stride offset : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => rangeProduct stride offset n * Nat.factorial (stride * n + offset)

private def intervalProduct : Nat → Nat
  | 0 => 1
  | n+1 => intervalProduct n * Nat.factorial (n+1)

example (stride offset n : Nat) :
    rangeProduct stride offset n = ∏ i ∈ range n, Nat.factorial (stride * i + offset) := by
  induction n with
  | zero => simp [rangeProduct]
  | succ n ih => rw [rangeProduct, prod_range_succ, ih]

example (n : Nat) : intervalProduct n = ∏ i ∈ Icc 1 n, Nat.factorial i := by
  induction n with
  | zero => simp [intervalProduct]
  | succ n ih => rw [intervalProduct, prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih]

#print axioms factorialZeroEquation
#print axioms factorialSuccEquation
#print axioms zeroEquation
#print axioms succEquation
#print axioms atZero
#print axioms atOne
#print axioms atTwo
#print axioms atSucc
#print axioms prodIcc
#print axioms prodRangeSuccFactorial
#print axioms prodRangeFactorialSucc
#print axioms atTwoMul
#print axioms atFourMul

end OmegaProofs.SuperFactorial
