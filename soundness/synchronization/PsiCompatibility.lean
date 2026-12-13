import Std

namespace Omega.Synchronization.Compiler.Compatibility

-- This is the exact interface for reporting, not a credential. The producer
-- must supply the complete projection independently of its summary.
structure Summary where
  rows : Nat
  obligations : Nat
  firstRow : Nat
  firstTag : Nat
  deriving DecidableEq, Repr

def summarize (xs : List Nat) : Summary :=
  let effects := xs.filter (· != 0)
  let first := effects.headD 0
  ⟨xs.length, effects.length, if first == 0 then 0 else xs.findIdx (· != 0) + 1, first⟩

-- Zero is the only neutral code. Unknown instructions, including future
-- nonzero codes, require attention. No empty-module fallback.
def check (claimed : Summary) (xs : List Nat) : Bool :=
  decide (claimed = summarize xs) && !xs.isEmpty && xs.all (· == 0)

theorem absence_iff {r : Summary} {xs : List Nat} :
    check r xs = true ↔ r = summarize xs ∧ xs ≠ [] ∧ ∀ x ∈ xs, x = 0 := by
  simp [check, and_assoc]

theorem unsupported {r : Summary} {xs : List Nat} {tag : Nat}
    (occurs : tag ∈ xs) (effect : tag ≠ 0) : check r xs = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  exact effect ((absence_iff.mp bad).2.2 tag occurs)

-- Composes over any order of machines, blocks and rows. No bound on
-- visits, recursion depth or the number of logical workers.
theorem append_iff {a b : List Nat} (ha : a ≠ []) (hb : b ≠ []) :
    check (summarize (a ++ b)) (a ++ b) = true ↔
      check (summarize a) a = true ∧ check (summarize b) b = true := by
  simp [absence_iff, ha, hb, or_imp, forall_and]

-- Every blocked group must have a member at a blocking row. Proving
-- correspondence between concrete blocked states and this witness is a
-- separate runtime obligation, deliberately exposed here.
def BlockWitness (rows : List Nat) (blocked : Nat → Prop) : Prop :=
  ∃ worker tag, blocked worker ∧ tag ∈ rows ∧ tag ≠ 0

theorem no_witness {r : Summary} {xs : List Nat} (ok : check r xs = true)
    (blocked : Nat → Prop) : ¬ BlockWitness xs blocked := by
  rintro ⟨_, tag, _, occurs, effect⟩
  exact effect ((absence_iff.mp ok).2.2 tag occurs)

#print axioms absence_iff
#print axioms unsupported
#print axioms append_iff
#print axioms no_witness

end Omega.Synchronization.Compiler.Compatibility
