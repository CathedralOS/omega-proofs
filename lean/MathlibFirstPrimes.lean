module

public import Mathlib.Data.Nat.Prime.Nth

public section

namespace OmegaProofs.FirstPrimes

theorem rankZero : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
theorem rankOne : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
theorem rankTwo : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
theorem rankThree : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
theorem rankFour : Nat.nth Nat.Prime 4 = 11 := Nat.nth_prime_four_eq_eleven

-- The countdown for a period d+1 reaches zero exactly at its multiples.
private def untilMultiple (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => match untilMultiple d n with | 0 => d | k+1 => k

private theorem countdown (d n : ℕ) :
    untilMultiple d n ≤ d ∧ d+1 ∣ n + untilMultiple d n := by
  induction n with
  | zero => simp [untilMultiple]
  | succ n ih =>
    cases h : untilMultiple d n with
    | zero =>
      rw [h, Nat.add_zero] at ih
      simp only [untilMultiple, h]
      have hsum := Nat.dvd_add ih.2 (dvd_refl (d+1))
      exact ⟨le_rfl, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsum⟩
    | succ k =>
      rw [h] at ih
      simp only [untilMultiple, h]
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2⟩

private theorem divides (d n : ℕ) : untilMultiple d n = 0 ↔ d+1 ∣ n := by
  obtain ⟨hb, hd⟩ := countdown d n
  constructor
  · intro h; simpa [h] using hd
  · intro h
    have hc := (Nat.dvd_add_iff_right h).mpr hd
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hc
    omega

private def noDivisor (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => if untilMultiple (k+1) n = 0 then 0 else noDivisor n k

private theorem trials (n k : ℕ) :
    noDivisor n k = 1 ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬d ∣ n := by
  induction k with
  | zero => simp [noDivisor]; omega
  | succ k ih =>
    simp only [noDivisor, divides]
    split <;> rename_i h
    · simp only [Nat.zero_ne_one, false_iff]
      intro all; exact all (k+1+1) (by omega) (by omega) h
    · rw [ih]
      constructor
      · intro all d lo hi hd
        rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact h hd
        · exact all d lo (by omega) hd
      · intro all d lo hi; exact all d lo (by omega)

private theorem trials_bit (n k : ℕ) : noDivisor n k = 0 ∨ noDivisor n k = 1 := by
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih => rw [noDivisor]; split <;> simp_all

private def isPrime : ℕ → ℕ
  | 0 | 1 => 0
  | k+2 => noDivisor (k+2) k

private theorem primeFlag (n : ℕ) : isPrime n = if n.Prime then 1 else 0 := by
  obtain _ | _ | k := n
  · decide
  · decide
  · have H : noDivisor (k+2) k = 1 ↔ (k+2).Prime := by
      rw [trials, Nat.prime_def_lt']
      grind
    rw [isPrime]
    split <;> grind [trials_bit (k+2) k]

private def primeCount : ℕ → ℕ
  | 0 => 0
  | n+1 => primeCount n + isPrime n

private theorem count_eq (n : ℕ) : primeCount n = Nat.count Nat.Prime n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [primeCount, ih, primeFlag, Nat.count_succ]

-- This equivalence lets Omega prove each exact rank using primality of the output
-- and a strict prefix count. Every declared output in the module is positive.
example (k p : ℕ) (hp : p ≠ 0) :
    Nat.nth Nat.Prime k = p ↔ isPrime p = 1 ∧ primeCount p = k := by
  rw [primeFlag, count_eq]
  simp only [ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not]
  constructor
  · rintro rfl
    exact ⟨Nat.nth_mem_of_ne_zero hp, Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hp)⟩
  · rintro ⟨h,rfl⟩
    exact Nat.nth_count h

#print axioms rankZero
#print axioms rankOne
#print axioms rankTwo
#print axioms rankThree
#print axioms rankFour

end OmegaProofs.FirstPrimes
