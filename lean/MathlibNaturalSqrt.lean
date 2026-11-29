module

public import Mathlib.Data.Nat.Sqrt
import all Mathlib.Data.Nat.Sqrt
import Lean

public section

namespace OmegaProofs.NaturalSqrt

theorem sqrt_zero : Nat.sqrt 0 = 0 :=
  @Nat.sqrt_zero

theorem sqrt_one : Nat.sqrt 1 = 1 :=
  @Nat.sqrt_one

theorem sqrt_two : Nat.sqrt 2 = 1 :=
  @Nat.sqrt_two

theorem sqrt_le_sqrt : ∀ {m n : ℕ}, m ≤ n → m.sqrt ≤ n.sqrt :=
  @Nat.sqrt_le_sqrt

theorem sqrt_succ_le_succ_sqrt : ∀ (n : ℕ), n.succ.sqrt ≤ n.sqrt.succ :=
  @Nat.sqrt_succ_le_succ_sqrt

theorem le_three_of_sqrt_eq_one : ∀ {n : ℕ}, n.sqrt = 1 → n ≤ 3 :=
  @Nat.le_three_of_sqrt_eq_one

theorem sqrt_eq_zero : ∀ {n : ℕ}, n.sqrt = 0 ↔ n = 0 :=
  @Nat.sqrt_eq_zero

theorem sqrt_pos : ∀ {n : ℕ}, 0 < n.sqrt ↔ 0 < n :=
  @Nat.sqrt_pos

theorem sqrt_one_simp1_1 : ∀ {n a : ℕ},
  (a = n.sqrt) = (a * a ≤ n ∧ n < (a + 1) * (a + 1)) :=
  @Nat.sqrt_one._simp_1_1

theorem sqrt_zero_simp1_1 : ∀ {n a : ℕ},
  (a = n.sqrt) = (a * a ≤ n ∧ n < (a + 1) * (a + 1)) :=
  @Nat.sqrt_zero._simp_1_1

theorem sqrt_two_simp1_1 : ∀ {n a : ℕ},
  (a = n.sqrt) = (a * a ≤ n ∧ n < (a + 1) * (a + 1)) :=
  @Nat.sqrt_two._simp_1_1

theorem sqrt_add_eq_proof1_1 : ∀ {a : ℕ} (n : ℕ),
  a ≤ n + n → n * n + a < n.succ * n.succ :=
  @Nat.sqrt_add_eq._proof_1_1

theorem sqrt_add_eq_proof1_2 : ∀ {a : ℕ} (n : ℕ), n * n ≤ n * n + a :=
  @Nat.sqrt_add_eq._proof_1_2

theorem sqrt_eq_zero_proof1_1 : ∀ {n : ℕ},
  n.sqrt = 0 → (n.sqrt < 1 ↔ n < 1 * 1) → n = 0 :=
  @Nat.sqrt_eq_zero._proof_1_1

theorem sqrt_eq_zero_proof1_2 : ∀ {n : ℕ}, n = 0 → n.sqrt = 0 :=
  @Nat.sqrt_eq_zero._proof_1_2

theorem le_three_of_sqrt_eq_one_proof1_1 : ∀ {n : ℕ}, n.sqrt = 1 → n.sqrt < 2 :=
  @Nat.le_three_of_sqrt_eq_one._proof_1_1

theorem sqrt_lt_self_proof1_1 : ∀ {n : ℕ}, n * 1 < n * n → n < n * n :=
  @Nat.sqrt_lt_self._proof_1_1

theorem lt_succ_sqrtPow : ∀ (n : ℕ), n < n.sqrt.succ ^ 2 :=
  @Nat.lt_succ_sqrt'

theorem sqrt_lePow : ∀ (n : ℕ), n.sqrt ^ 2 ≤ n :=
  @Nat.sqrt_le'

theorem sqrt_eq : ∀ (n : ℕ), (n * n).sqrt = n :=
  @Nat.sqrt_eq

theorem sqrt_add_eq : ∀ {a : ℕ} (n : ℕ), a ≤ n + n → (n * n + a).sqrt = n :=
  @Nat.sqrt_add_eq

theorem eq_sqrt : ∀ {n a : ℕ}, a = n.sqrt ↔ a * a ≤ n ∧ n < (a + 1) * (a + 1) :=
  @Nat.eq_sqrt

theorem exists_mul_self : ∀ (x : ℕ), (∃ n, n * n = x) ↔ x.sqrt * x.sqrt = x :=
  @Nat.exists_mul_self

theorem le_sqrt : ∀ {m n : ℕ}, m ≤ n.sqrt ↔ m * m ≤ n :=
  @Nat.le_sqrt

theorem sqrt_lt : ∀ {m n : ℕ}, m.sqrt < n ↔ m < n * n :=
  @Nat.sqrt_lt

theorem sqrt_mul_sqrt_lt_succ : ∀ (n : ℕ), n.sqrt * n.sqrt < n + 1 :=
  @Nat.sqrt_mul_sqrt_lt_succ

theorem succ_le_succ_sqrt : ∀ (n : ℕ), n + 1 ≤ (n.sqrt + 1) * (n.sqrt + 1) :=
  @Nat.succ_le_succ_sqrt

theorem sqrt_lt_simp1_2 : ∀ {m n : ℕ}, (m ≤ n.sqrt) = (m * m ≤ n) :=
  @Nat.sqrt_lt._simp_1_2

theorem sqrt_eqPow : ∀ (n : ℕ), (n ^ 2).sqrt = n :=
  @Nat.sqrt_eq'

theorem sqrt_add_eqPow : ∀ {a : ℕ} (n : ℕ), a ≤ n + n → (n ^ 2 + a).sqrt = n :=
  @Nat.sqrt_add_eq'

theorem eq_sqrtPow : ∀ {n a : ℕ}, a = n.sqrt ↔ a ^ 2 ≤ n ∧ n < (a + 1) ^ 2 :=
  @Nat.eq_sqrt'

theorem exists_mul_selfPow : ∀ (x : ℕ), (∃ n, n ^ 2 = x) ↔ x.sqrt ^ 2 = x :=
  @Nat.exists_mul_self'

theorem le_sqrtPow : ∀ {m n : ℕ}, m ≤ n.sqrt ↔ m ^ 2 ≤ n :=
  @Nat.le_sqrt'

theorem sqrt_ltPow : ∀ {m n : ℕ}, m.sqrt < n ↔ m < n ^ 2 :=
  @Nat.sqrt_lt'

theorem sqrt_mul_sqrt_lt_succPow : ∀ (n : ℕ), n.sqrt ^ 2 < n + 1 :=
  @Nat.sqrt_mul_sqrt_lt_succ'

theorem succ_le_succ_sqrtPow : ∀ (n : ℕ), n + 1 ≤ (n.sqrt + 1) ^ 2 :=
  @Nat.succ_le_succ_sqrt'

theorem sqrt_ltPow_simp1_2 : ∀ {m n : ℕ}, (m ≤ n.sqrt) = (m ^ 2 ≤ n) :=
  @Nat.sqrt_lt'._simp_1_2

theorem add_one_sqrt_le_of_ne_zero : ∀ {n : ℕ}, n ≠ 0 → (n + 1).sqrt ≤ n :=
  @Nat.add_one_sqrt_le_of_ne_zero

theorem sqrt_lt_self : ∀ {n : ℕ}, 1 < n → n.sqrt < n :=
  @Nat.sqrt_lt_self

theorem sqrt_le_self : ∀ (n : ℕ), n.sqrt ≤ n :=
  @Nat.sqrt_le_self

theorem sqrt_le_add : ∀ (n : ℕ), n ≤ n.sqrt * n.sqrt + n.sqrt + n.sqrt :=
  @Nat.sqrt_le_add

theorem le_sqrt_of_eq_mul : ∀ {a b c : ℕ}, a = b * c → b ≤ a.sqrt ∨ c ≤ a.sqrt :=
  @Nat.le_sqrt_of_eq_mul

theorem log2_two : Nat.log2 2 = 1 :=
  @Nat.log2_two

theorem not_exists_sq : ∀ {m n : ℕ}, m * m < n → n < (m + 1) * (m + 1) → ¬∃ t, t * t = n :=
  @Nat.not_exists_sq

theorem not_exists_sqPow : ∀ {m n : ℕ}, m ^ 2 < n → n < (m + 1) ^ 2 → ¬∃ t, t ^ 2 = n :=
  @Nat.not_exists_sq'

theorem not_exists_sq_proof1_1 : ∀ {m : ℕ} (t : ℕ), m < t → t < m + 1 → False :=
  @Nat.not_exists_sq._proof_1_1

theorem sqrt_succ_le_succ_sqrt_proof1_1 : ∀ (n : ℕ),
  n ≤ n.sqrt * n.sqrt + n.sqrt + n.sqrt → n.succ < n.sqrt.succ.succ * n.sqrt.succ.succ :=
  @Nat.sqrt_succ_le_succ_sqrt._proof_1_1

theorem sqrt_lt_simp1_1 : ∀ {α : Type u} [LinearOrder α] {a b : α},
  (b < a) = ¬a ≤ b :=
  @Nat.sqrt_lt._simp_1_1

theorem sqrt_ltPow_simp1_1 : ∀ {α : Type u} [LinearOrder α] {a b : α},
  (b < a) = ¬a ≤ b :=
  @Nat.sqrt_lt'._simp_1_1

open Lean Elab Command in
run_elab
  let prefixName := Name.num `_private.Mathlib.Data.Nat.Sqrt 0
  for (wrapper, suffix) in [
      (`OmegaProofs.NaturalSqrt.sqrt_one_simp1_1, `Nat.sqrt_one._simp_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_zero_simp1_1, `Nat.sqrt_zero._simp_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_two_simp1_1, `Nat.sqrt_two._simp_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_add_eq_proof1_1, `Nat.sqrt_add_eq._proof_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_add_eq_proof1_2, `Nat.sqrt_add_eq._proof_1_2),
      (`OmegaProofs.NaturalSqrt.sqrt_eq_zero_proof1_1, `Nat.sqrt_eq_zero._proof_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_eq_zero_proof1_2, `Nat.sqrt_eq_zero._proof_1_2),
      (`OmegaProofs.NaturalSqrt.le_three_of_sqrt_eq_one_proof1_1, `Nat.le_three_of_sqrt_eq_one._proof_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_lt_self_proof1_1, `Nat.sqrt_lt_self._proof_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_lt_simp1_2, `Nat.sqrt_lt._simp_1_2),
      (`OmegaProofs.NaturalSqrt.sqrt_ltPow_simp1_2, `Nat.sqrt_lt'._simp_1_2),
      (`OmegaProofs.NaturalSqrt.not_exists_sq_proof1_1, `Nat.not_exists_sq._proof_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_succ_le_succ_sqrt_proof1_1, `Nat.sqrt_succ_le_succ_sqrt._proof_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_lt_simp1_1, `Nat.sqrt_lt._simp_1_1),
      (`OmegaProofs.NaturalSqrt.sqrt_ltPow_simp1_1, `Nat.sqrt_lt'._simp_1_1)] do
    let .thmInfo info ← getConstInfo wrapper | throwError "expected a theorem at {wrapper}"
    let .const target _ := info.value | throwError "expected a direct private reference in {wrapper}"
    unless target == prefixName ++ suffix do throwError "wrong private declaration in {wrapper}"

-- A natural comparison in Omega supplies its offset. Both representations
-- below include the exact boundary, including the zero offset.
example (a b : ℕ) : a ≤ b ↔ ∃ d, b = a+d := by
  constructor
  · intro h; exact ⟨b-a, by omega⟩
  · rintro ⟨d,rfl⟩; omega
example (a b : ℕ) : a < b ↔ ∃ d, b = a+1+d := by
  constructor
  · intro h; exact ⟨b-a-1, by omega⟩
  · rintro ⟨d,rfl⟩; omega
example (x y a b : ℕ) (h : x ≤ y ↔ a ≤ b) : y < x ↔ b < a := by
  simpa only [not_le] using not_congr h
example (n k : ℕ) (h : k = 0 ↔ n = 0) : 0 < k ↔ 0 < n := by
  simpa only [← Nat.pos_iff_ne_zero] using not_congr h
example (P Q : Prop) : (P = Q) ↔ (P ↔ Q) := ⟨Iff.of_eq, propext⟩

-- Every input has a root, a remainder measured from its square, and room up
-- to the next square. Conversely these two offsets recover both floor bounds.
example (n : ℕ) : ∃ k r g : ℕ, n = k*k+r ∧ 2*k = g+r := by
  let k := n.sqrt
  have lower : k*k ≤ n := Nat.sqrt_le n
  have upper : n ≤ k*k+k+k := Nat.sqrt_le_add n
  exact ⟨k,n-k*k,2*k-(n-k*k),by omega,by omega⟩

example (k n : ℕ) : (k*k ≤ n ∧ n < (k+1)*(k+1)) ↔
    ∃ r g, n = k*k+r ∧ 2*k = g+r := by
  simp only [Nat.succ_mul, Nat.mul_succ]
  constructor
  · rintro ⟨hl,hu⟩; exact ⟨n-k*k,2*k-(n-k*k),by omega,by omega⟩
  · rintro ⟨r,g,he,hr⟩; omega

example (P : ℕ → Prop) (k : ℕ) (hk : P k) : ∃ t, P t := ⟨k,hk⟩
example (k : ℕ) : k^2 = k*k := Nat.pow_two k
example (n a : ℕ) : (a+1 ≤ n) ↔ a < n := Iff.rfl
example (n a : ℕ) : (a < n+1) ↔ a ≤ n := Nat.lt_succ_iff
-- The two ascending input forms cover exactly the source hypotheses for the
-- strict estimate and its one-step, nonzero version.
example (n : ℕ) : 1 < n ↔ ∃ k, n = k+2 := by
  constructor
  · intro h; exact ⟨n-2, by omega⟩
  · rintro ⟨k,rfl⟩; omega
example (n : ℕ) : n ≠ 0 ↔ ∃ k, n = k+1 := by
  constructor
  · intro h; exact ⟨n-1, by omega⟩
  · rintro ⟨k,rfl⟩; omega
example (a b : ℕ) : (∃ d, b = a+d) ∨ (∃ d, a = b+d) := by
  rcases le_total a b with h | h
  · exact .inl ⟨b-a, by omega⟩
  · exact .inr ⟨a-b, by omega⟩
example (n m : ℕ) : (m*m < n ∧ n < (m+1)*(m+1)) ↔
    ∃ q g, n = m*m+(q+1) ∧ 2*m = g+(q+1) := by
  simp only [Nat.succ_mul, Nat.mul_succ]
  constructor
  · rintro ⟨hl,hu⟩; exact ⟨n-m*m-1,2*m-(n-m*m),by omega,by omega⟩
  · rintro ⟨q,g,he,hr⟩; omega
example (P : ℕ → Prop) : (¬∃ t, P t) ↔ ∀ t, P t → (0 : ℕ) = 1 := by simp
example (n k : ℕ) (h : n ≠ 0) : n.log2 = k ↔ 2^k ≤ n ∧ n < 2^(k+1) :=
  Nat.log2_eq_iff h

-- Omega takes a relation, two values, totality at this pair, and elimination
-- from False. Strict comparison supplies its non-strict bound and exclusion.
-- These are exactly the fields used for any carrier and universe.
example {α : Type u} [LinearOrder α] (a b : α) :
    (b < a) ↔ (b ≤ a ∧ ¬a ≤ b) := lt_iff_le_not_ge
example {α : Type u} [LinearOrder α] (a b : α) (q : Prop) (ab : a≤b → q) (ba : b≤a → q) : q :=
  (le_total a b).elim ab ba
example {p q : Prop} : (∀ r : Prop, (p → q → r) → r) ↔ p ∧ q := by
  constructor
  · intro h; exact h _ And.intro
  · rintro ⟨hp,hq⟩ r select; exact select hp hq
example {p : Prop} : False → p := False.elim

#print axioms sqrt_zero
#print axioms sqrt_one
#print axioms sqrt_two
#print axioms sqrt_le_sqrt
#print axioms sqrt_succ_le_succ_sqrt
#print axioms le_three_of_sqrt_eq_one
#print axioms sqrt_eq_zero
#print axioms sqrt_pos
#print axioms sqrt_one_simp1_1
#print axioms sqrt_zero_simp1_1
#print axioms sqrt_two_simp1_1
#print axioms sqrt_add_eq_proof1_1
#print axioms sqrt_add_eq_proof1_2
#print axioms sqrt_eq_zero_proof1_1
#print axioms sqrt_eq_zero_proof1_2
#print axioms le_three_of_sqrt_eq_one_proof1_1
#print axioms sqrt_lt_self_proof1_1
#print axioms lt_succ_sqrtPow
#print axioms sqrt_lePow
#print axioms sqrt_eq
#print axioms sqrt_add_eq
#print axioms eq_sqrt
#print axioms exists_mul_self
#print axioms le_sqrt
#print axioms sqrt_lt
#print axioms sqrt_mul_sqrt_lt_succ
#print axioms succ_le_succ_sqrt
#print axioms sqrt_lt_simp1_2
#print axioms sqrt_eqPow
#print axioms sqrt_add_eqPow
#print axioms eq_sqrtPow
#print axioms exists_mul_selfPow
#print axioms le_sqrtPow
#print axioms sqrt_ltPow
#print axioms sqrt_mul_sqrt_lt_succPow
#print axioms succ_le_succ_sqrtPow
#print axioms sqrt_ltPow_simp1_2
#print axioms add_one_sqrt_le_of_ne_zero
#print axioms sqrt_lt_self
#print axioms sqrt_le_self
#print axioms sqrt_le_add
#print axioms le_sqrt_of_eq_mul
#print axioms log2_two
#print axioms not_exists_sq
#print axioms not_exists_sqPow
#print axioms not_exists_sq_proof1_1
#print axioms sqrt_succ_le_succ_sqrt_proof1_1
#print axioms sqrt_lt_simp1_1
#print axioms sqrt_ltPow_simp1_1

end OmegaProofs.NaturalSqrt
