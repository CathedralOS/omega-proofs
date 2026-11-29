module

public import Mathlib.Data.Nat.PSub
import all Mathlib.Data.Nat.PSub
import Lean

public section

namespace OmegaProofs.PartialSubtraction

theorem ppred_eq_none : ∀ {n : ℕ}, n.ppred = none ↔ n = 0 :=
  @Nat.ppred_eq_none

set_option linter.auxLemma false in
theorem ppred_eq_none_simp_1 : ∀ {n : ℕ}, (n.ppred = none) = (n = 0) :=
  @Nat.ppred_eq_none._simp_1

theorem ppred_eq_pred : ∀ {n : ℕ}, 0 < n → n.ppred = some n.pred :=
  @Nat.ppred_eq_pred

theorem ppred_eq_some : ∀ {m n : ℕ}, n.ppred = some m ↔ m.succ = n :=
  @Nat.ppred_eq_some

set_option linter.auxLemma false in
theorem ppred_eq_some_simp_1 : ∀ {m n : ℕ}, (n.ppred = some m) = (m.succ = n) :=
  @Nat.ppred_eq_some._simp_1

theorem ppred_succ : ∀ {n : ℕ}, n.succ.ppred = some n :=
  @Nat.ppred_succ

theorem ppred_zero : Nat.ppred 0 = none :=
  @Nat.ppred_zero

theorem pred_eq_ppred : ∀ (n : ℕ), n.pred = n.ppred.getD 0 :=
  @Nat.pred_eq_ppred

theorem psubGuarded_eq_1 : ∀ (m n : ℕ), m.psub' n = if n ≤ m then some (m - n) else none :=
  @Nat.psub'.eq_1

theorem psubGuarded_eq_psub : ∀ (m n : ℕ), m.psub' n = m.psub n :=
  @Nat.psub'_eq_psub

theorem psub_eq_1 : ∀ (m : ℕ), m.psub 0 = some m :=
  @Nat.psub.eq_1

theorem psub_eq_2 : ∀ (m n : ℕ), m.psub n.succ = m.psub n >>= Nat.ppred :=
  @Nat.psub.eq_2

theorem psub_add : ∀ m n k : ℕ, m.psub (n+k) = (m.psub n).bind (fun x => x.psub k) :=
  @Nat.psub_add

theorem psub_eq_none : ∀ {m n : ℕ}, m.psub n = none ↔ m < n :=
  @Nat.psub_eq_none

theorem psub_eq_some : ∀ {m n k : ℕ}, m.psub n = some k ↔ k + n = m :=
  @Nat.psub_eq_some

theorem psub_eq_sub : ∀ {m n : ℕ}, n ≤ m → m.psub n = some (m - n) :=
  @Nat.psub_eq_sub

theorem psub_succ : ∀ {m n : ℕ}, m.psub n.succ = m.psub n >>= Nat.ppred :=
  @Nat.psub_succ

theorem psub_zero : ∀ {m : ℕ}, m.psub 0 = some m :=
  @Nat.psub_zero

theorem sub_eq_psub : ∀ (m n : ℕ), m - n = (m.psub n).getD 0 :=
  @Nat.sub_eq_psub

theorem psub_eq_none_proof_1_1 : ∀ {m n : ℕ} (val : ℕ),
  m.psub n = some val → (some val = none ↔ m < n) :=
  @Nat.psub_eq_none._proof_1_1

theorem psub_eq_some_simp_1_3 : ∀ {α : Sort u} {a b : α}, (a = b) = (b = a) :=
  @Nat.psub_eq_some._simp_1_3

open Lean Elab Command in
run_elab
  let prefixName := Name.num `_private.Mathlib.Data.Nat.PSub 0
  for (wrapper, suffix) in [
      (`OmegaProofs.PartialSubtraction.psub_eq_none_proof_1_1, `Nat.psub_eq_none._proof_1_1),
      (`OmegaProofs.PartialSubtraction.psub_eq_some_simp_1_3, `Nat.psub_eq_some._simp_1_3)] do
    let .thmInfo info ← getConstInfo wrapper | throwError "expected theorem {wrapper}"
    let .const target _ := info.value | throwError "expected direct reference in {wrapper}"
    unless target == prefixName ++ suffix do throwError "wrong private constant in {wrapper}"

-- Zero encodes None and every successor encodes Some of its predecessor.
-- Both round trips ensure that underflow and a result of zero stay distinct.
private def encode : Option ℕ → ℕ
  | none => 0
  | some n => n+1
private def decode : ℕ → Option ℕ
  | 0 => none
  | n+1 => some n

example (o : Option ℕ) : decode (encode o) = o := by cases o <;> rfl
example (n : ℕ) : encode (decode n) = n := by cases n <;> rfl
example (o : Option ℕ) : encode o = 0 ↔ o = none := by cases o <;> simp [encode]
example (o : Option ℕ) (k : ℕ) : encode o = k+1 ↔ o = some k := by cases o <;> simp [encode]
example (o : Option ℕ) : (decode (encode o)).getD 0 = o.getD 0 := by cases o <;> rfl

private def codedPred : ℕ → ℕ
  | 0 => 0
  | n+1 => n+1
private def bindPred : ℕ → ℕ
  | 0 => 0
  | v+1 => codedPred v
private def codedSub (m : ℕ) : ℕ → ℕ
  | 0 => m+1
  | n+1 => bindPred (codedSub m n)

example (n : ℕ) : encode n.ppred = codedPred n := by cases n <;> rfl
private theorem bind_pred (o : Option ℕ) : encode (o.bind Nat.ppred) = bindPred (encode o) := by
  cases o with
  | none => rfl
  | some n => cases n <;> rfl
private theorem sub_code (m n : ℕ) : encode (Nat.psub m n) = codedSub m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change encode ((m.psub n).bind Nat.ppred) = bindPred (codedSub m n)
    rw [bind_pred, ih]

example (m n : ℕ) : encode (Nat.psub' m n) = if n-m = 0 then (m-n)+1 else 0 := by
  simp only [Nat.psub', Nat.sub_eq_zero_iff_le]; split <;> rfl
example (o : Option ℕ) (k : ℕ) :
    encode (o.bind (fun v => v.psub k)) =
      (match encode o with | 0 => 0 | v+1 => codedSub v k) := by
  cases o with
  | none => rfl
  | some n => exact sub_code n k

-- The two input forms cover all naturals and each branch remembers its full offset.
example (m n : ℕ) : (∃ k, m = k+n) ∨ (∃ k, n = (m+1)+k) := by
  by_cases h : n ≤ m
  · exact .inl ⟨m-n,by omega⟩
  · exact .inr ⟨n-(m+1),by omega⟩
example (m n : ℕ) : n ≤ m ↔ ∃ k, m = k+n := by
  constructor
  · intro h; exact ⟨m-n,by omega⟩
  · rintro ⟨k,rfl⟩; omega
example (m n : ℕ) : m < n ↔ ∃ k, n = (m+1)+k := by
  constructor
  · intro h; exact ⟨n-(m+1),by omega⟩
  · rintro ⟨k,rfl⟩; omega
example (t k n : ℕ) : t+n = k+n ↔ t = k := by omega
example (t : ℕ) : (some t : Option ℕ) ≠ none := by simp
example : ((0 : ℕ) = 1) ↔ False := by simp
example (P Q : Prop) : (P = Q) ↔ (P ↔ Q) := ⟨Iff.of_eq,propext⟩

-- Equality is equivalent to indistinguishability by every predicate, including
-- when the elements are proofs. Taking equality with a recovers the original equality.
example {α : Sort u} (a b : α) : a = b ↔ ∀ P : α → Prop, P a ↔ P b := by
  constructor
  · rintro rfl P; exact Iff.rfl
  · intro h; exact (h (fun x => a = x)).mp rfl
example (p q : Prop) :
    (∀ r : Prop, ((p → q) → (q → p) → r) → r) ↔ (p ↔ q) := by
  constructor
  · intro h; exact h _ Iff.intro
  · intro h r choose; exact choose h.mp h.mpr

#print axioms ppred_eq_none
#print axioms ppred_eq_none_simp_1
#print axioms ppred_eq_pred
#print axioms ppred_eq_some
#print axioms ppred_eq_some_simp_1
#print axioms ppred_succ
#print axioms ppred_zero
#print axioms pred_eq_ppred
#print axioms psubGuarded_eq_1
#print axioms psubGuarded_eq_psub
#print axioms psub_eq_1
#print axioms psub_eq_2
#print axioms psub_add
#print axioms psub_eq_none
#print axioms psub_eq_some
#print axioms psub_eq_sub
#print axioms psub_succ
#print axioms psub_zero
#print axioms sub_eq_psub
#print axioms psub_eq_none_proof_1_1
#print axioms psub_eq_some_simp_1_3

end OmegaProofs.PartialSubtraction
