import Init.Data.Nat.Lemmas

namespace OmegaProofs

theorem natPowZero (x : Nat) : x ^ 0 = 1 := Nat.pow_zero x
#print axioms natPowZero

theorem natPowSucc (x n : Nat) : x ^ n.succ = x ^ n * x := Nat.pow_succ x n
#print axioms natPowSucc

theorem natPowAddOne (x n : Nat) : x ^ (n + 1) = x ^ n * x := Nat.pow_add_one x n
#print axioms natPowAddOne

theorem natPowOne (x : Nat) : x ^ 1 = x := Nat.pow_one x
#print axioms natPowOne

theorem natPowSuccPrime {x n : Nat} : x ^ n.succ = x * x ^ n := Nat.pow_succ'
#print axioms natPowSuccPrime

theorem natPowAddOnePrime {x n : Nat} : x ^ (n + 1) = x * x ^ n := Nat.pow_add_one'
#print axioms natPowAddOnePrime

theorem natOnePow (n : Nat) : 1 ^ n = 1 := Nat.one_pow n
#print axioms natOnePow

theorem natPowTwo (x : Nat) : x ^ 2 = x * x := Nat.pow_two x
#print axioms natPowTwo

theorem natPowAdd (x m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := Nat.pow_add x m n
#print axioms natPowAdd

theorem natPowAddPrime (x m n : Nat) : x ^ (m + n) = x ^ n * x ^ m := Nat.pow_add' x m n
#print axioms natPowAddPrime

theorem natPowMul (x m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := Nat.pow_mul x m n
#print axioms natPowMul

theorem natPowMulPrime (x m n : Nat) : x ^ (m * n) = (x ^ n) ^ m := Nat.pow_mul' x m n
#print axioms natPowMulPrime

theorem natMulPow (x y n : Nat) : (x * y) ^ n = x ^ n * y ^ n := Nat.mul_pow x y n
#print axioms natMulPow

end OmegaProofs
