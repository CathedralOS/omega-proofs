import PsiCoopShared

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi
open Omega.Synchronization.Psi.Nested

-- Suspended continuations must stay inside the admitted operand range.
def Sized (t : Nested.Thread) : Prop :=
  validIds t.code = true ∧ ∀ f ∈ t.stack, validIds f.resume = true

def weight (t : Nested.Thread) : Nat :=
  nodes t.code + (t.stack.map fun f => nodes f.resume).sum

theorem index_lt {t : Nested.Thread} (ok : Sized t) : index t.code < 16 := by
  have ids := ok.1
  cases h : t.code <;> simp [h, validIds, index] at ids ⊢ <;> omega

private theorem local_step {t u : Nested.Thread} {a b : Nat → Bool} {d : Bool}
    (ok : Sized t) (ran : Nested.step t a b d = some u) :
    Sized u ∧ weight u < weight t := by
  rcases t with ⟨held, sent, code, stack⟩
  cases code <;> simp only [Nested.step] at ran
  case ret =>
    cases stack with
    | nil => contradiction
    | cons f fs =>
      dsimp only at ran
      split at ran <;> cases ran
      simp [Sized, weight, nodes] at ok ⊢
      grind
  all_goals
    (try split at ran)
    all_goals cases ran
    all_goals simp [Sized, weight, nodes, Nested.enter, validIds] at ok ⊢
    all_goals grind

variable {n : Nat}

def safeIds (s : Nested.State n) : Prop := ∀ i, Sized (s i)

def budget (s : Nested.State n) (ids : List (Fin n)) : Nat :=
  (ids.map fun i => weight (s i)).sum

def fuel (s : Nested.State n) := budget s (List.finRange n)

theorem advance {s : Nested.State n} {i : Fin n} {t : Nested.Thread} {d : Bool}
    (ok : safeIds s) (ran : Nested.next? s i d = some t) :
    safeIds (Nested.update s i t) ∧ fuel (Nested.update s i t) < fuel s := by
  obtain ⟨valid, shorter⟩ := local_step (ok i) ran
  constructor
  · intro j
    unfold Nested.update
    split
    · exact valid
    · exact ok j
  · have aux (ids : List (Fin n)) :
        budget (Nested.update s i t) ids + (if i ∈ ids then 1 else 0) ≤ budget s ids := by
      induction ids with
      | nil => simp [budget]
      | cons j ids ih =>
        simp only [budget, List.map_cons, List.sum_cons, List.mem_cons] at ih ⊢
        by_cases same : j = i
        · subst j
          simp [Nested.update] at ih ⊢
          omega
        · simp [Nested.update, same, Ne.symm same] at ih ⊢
          omega
    simpa [fuel, Nat.lt_iff_add_one_le] using aux (List.finRange n)

#print axioms index_lt
#print axioms advance

end Omega.Synchronization.Coop
