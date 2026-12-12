import PsiCoopScheduler

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

-- Architecture-independent composition. Each decision is a worker and
-- delivery choice. Equality of the optional projections includes refusal
-- at any prefix, even when the remainder would otherwise be executable.
theorem interleave {σ τ α : Type} (project : σ → τ) (ok : σ → Prop)
    (native : σ → α → Option σ) (reference : τ → α → Option τ)
    (exactStep : ∀ s, ok s → ∀ choice,
      (native s choice).map project = reference (project s) choice)
    (preserveStep : ∀ s, ok s → ∀ choice t, native s choice = some t → ok t)
    (choices : List α) (s : σ) (valid : ok s) :
    (choices.foldlM native s).map project = choices.foldlM reference (project s) := by
  induction choices generalizing s with
  | nil => rfl
  | cons choice rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons, ← exactStep s valid choice]
    cases ran : native s choice with
    | none => rfl
    | some u => exact ih u (preserveStep s valid choice u ran)

variable {n : Nat} {a : Artifact}

abbrev Decision (n : Nat) := Fin n × Bool
abbrev Machine (n : Nat) := Nested.State n × Regs

def psiAdvance (s : Nested.State n) (d : Decision n) : Option (Nested.State n) :=
  (Nested.next? s d.1 d.2).map (Nested.update s d.1)

def nativeAdvance (m : Machine n) (d : Decision n) : Option (Machine n) :=
  (step m.1 m.2 d.1 d.2).map (fun (t, r) => (Nested.update m.1 d.1 t, r))

theorem all_interleavings (choices : List (Decision n)) {s : Nested.State n} {r}
    (path : Reachable .arbitrary a s r) :
    (choices.foldlM nativeAdvance (s, r)).map Prod.fst = choices.foldlM psiAdvance s := by
  refine interleave Prod.fst (fun m => Reachable .arbitrary a m.1 m.2)
    nativeAdvance psiAdvance ?_ ?_ choices (s, r) path
  · rintro ⟨workers, regs⟩ prior ⟨i, d⟩
    obtain ⟨_, _, ids, agree⟩ := refinement prior
    simp [nativeAdvance, psiAdvance, step_exact agree ids, Function.comp_def]
  · rintro ⟨workers, regs⟩ prior ⟨i, d⟩ after ran
    obtain ⟨⟨t, r'⟩, step, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact .advance prior trivial step

#print axioms interleave
#print axioms all_interleavings

end Omega.Synchronization.Coop
