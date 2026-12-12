import PsiCoopScheduler

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

variable {n : Nat} {a : Artifact} {s : Nested.State n} {r : Regs}

def finish (s : Nested.State n) (r : Regs) : Option (Nested.State n × Regs) :=
  if (List.finRange n).all fun i => Nested.finished (s i) then some (s, r) else none

def preferred (hints : List Hint) := hints.headD ⟨0, false⟩

-- Shared by the executable IO host and the pure reference driver.
def drive {M : Type → Type} [Monad M] (call : Option Call → M (Option Reply)) :
    Nat → List Hint → Nested.State n → Regs → M (Option (Nested.State n × Regs))
  | 0, _, s, r => pure (finish s r)
  | left + 1, hints, s, r => do
    let h := preferred hints
    let some i := pick s r h | return finish s r
    let reply ← call (request r (s i).code)
    let some (t, r') := checked s r i h.deliver reply | return none
    drive call left hints.tail (Nested.update s i t) r'

private theorem terminal {u : Nested.State n} {v : Regs}
    (done : finish s r = some (u, v)) :
    u = s ∧ v = r ∧ ∀ i, Nested.finished (u i) = true := by
  unfold finish at done
  split at done <;> try contradiction
  cases done
  simp_all

-- Even a faulty return function cannot authorize a non-Psi transition.
theorem drive_safe (call : Option Call → Option Reply) (left : Nat) (hints : List Hint)
    (path : Reachable .arbitrary a s r) {u : Nested.State n} {v : Regs}
    (done : drive (M := Id) call left hints s r = some (u, v)) :
    Reachable .arbitrary a u v ∧ ∀ i, Nested.finished (u i) = true := by
  induction left generalizing s r hints with
  | zero =>
    rw [drive] at done
    obtain ⟨rfl, rfl, finished⟩ := terminal done
    exact ⟨path, finished⟩
  | succ left ih =>
    rw [drive] at done
    dsimp only [bind, Id.run, pure] at done
    split at done
    · split at done
      · rename_i selected reply
        exact ih _ (.advance path trivial (checked_exact.mp reply).2) done
      · contradiction
    · obtain ⟨rfl, rfl, finished⟩ := terminal done
      exact ⟨path, finished⟩

theorem drive_complete (left : Nat) (hints : List Hint) (path : Reachable .arbitrary a s r)
    (bound : fuel s ≤ left) :
    ∃ u v, drive (M := Id) execute left hints s r = some (u, v) := by
  have stop (s : Nested.State n) (r : Regs) (done : ∀ i, Nested.finished (s i) = true) :
      ∃ u v, finish s r = some (u, v) := by
    exact ⟨s, r, by simp [finish, done]⟩
  induction left generalizing s r hints with
  | zero =>
    rw [drive]
    apply stop
    intro i
    cases done : Nested.finished (s i) with
    | true => rfl
    | false =>
      obtain ⟨_, _, _, ran⟩ := enabled path false ⟨i, done⟩
      have := shorter path ran
      omega
  | succ left ih =>
    rw [drive]
    dsimp only [bind, Id.run, pure]
    cases chosen : pick s r (preferred hints) with
    | none => exact stop s r (fallback path chosen)
    | some i =>
      have ready : (step s r i (preferred hints).deliver).isSome = true :=
        List.find?_some (p := fun j => (step s r j (preferred hints).deliver).isSome) chosen
      obtain ⟨⟨t, r'⟩, ran⟩ := Option.isSome_iff_exists.mp ready
      have good := checked_exact.mpr ⟨rfl, ran⟩
      have smaller := shorter path ran
      simp only [good]
      exact ih hints.tail (.advance path trivial ran) (by omega)

#print axioms drive_safe
#print axioms drive_complete

end Omega.Synchronization.Coop
