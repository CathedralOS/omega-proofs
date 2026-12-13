import PsiNativeFetch

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

-- A fetch machine keeps an entry-relative instruction pointer instead of
-- the list zipper. The memory supplied at each step may change arbitrarily
-- outside the mapped ELF. No instruction in the guest uses a data operand
-- in memory. The terminal syscall is modeled by the exit contract.
abbrev Memory := Nat → UInt8

def Mapped (a : NativeArtifact) (mem : Memory) : Prop :=
  ∀ addr b, Elf.loaded a.elf addr = some b → mem addr = b

inductive Core where
  | run (offset : Nat) (r : Regs) (cf : Bool) (edi : BitVec 32)
  | exited

def project : CPU → Core
  | .run past _ r c arg => .run past.length r c arg
  | .exited => .exited

def window (mem : Memory) (ip : Nat) : Bytes :=
  (List.range 5).map fun i => mem (ip + i)

def fetchStep (base : Nat) (mem : Memory) : Core → Option (Bool × Core)
  | .exited => none
  | .run pc r c arg =>
    -- Only the length of the prefix can affect the next offset.
    (tick (.run (List.replicate pc 0) (window mem (base + pc)) r c arg)).map
      (fun (retry, next) => (retry, project next))

private theorem local_decode {past bytes : Bytes} {r cf arg v}
    (go : tick (.run past bytes r cf arg) = some (false, v)) (tail : Bytes) :
    (tick (.run (List.replicate past.length 0) ((bytes ++ tail).take 5) r cf arg)).map
      (fun (retry, next) => (retry, project next)) = some (false, project v) := by
  simp only [tick] at go
  repeat' first | contradiction | split at go
  all_goals
    cases Option.some.inj go <;> simp_all [tick, project]

variable {env : AdmittedEnvironment} {a : NativeArtifact} {s v : CPU} {mem : Memory}

private theorem window_eq {past bytes : Bytes} {r cf arg}
    (path : NativeReachable env a (.run past bytes r cf arg)) (reads : Mapped a mem) :
    ∃ tail, window mem (Elf.entry a.elf + past.length) = (bytes ++ tail).take 5 := by
  let buf := window mem (Elf.entry a.elf + past.length)
  have len : buf.length = 5 := by simp [buf, window]
  refine ⟨buf.drop bytes.length, List.ext_getElem ?_ ?_⟩
  · change buf.length = _
    simp only [List.length_take, List.length_append, List.length_drop, len]
    omega
  · intro i h₁ h₂
    rw [List.getElem_take]
    by_cases hi : i < bytes.length
    · rw [List.getElem_append_left hi]
      simp only [window, List.getElem_map, List.getElem_range, Nat.add_assoc]
      exact reads _ _ (fetch_identity path i hi)
    · simp only [buf, List.getElem_append_right (Nat.le_of_not_gt hi), List.getElem_drop,
          Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

theorem fetch_step (path : NativeReachable env a s) (reads : Mapped a mem)
    (go : tick s = some (false, v)) :
    fetchStep (Elf.entry a.elf) mem (project s) = some (false, project v) := by
  cases s with
  | exited => contradiction
  | run =>
    obtain ⟨tail, eq⟩ := window_eq path reads
    rw [project, fetchStep, eq]
    exact local_decode go tail


-- A memory satisfying the load contract always exists.
theorem mapping_exists (a : NativeArtifact) : ∃ m, Mapped a m :=
  ⟨fun addr => (Elf.loaded a.elf addr).getD 0, fun _ _ h => by simp [h]⟩

inductive FetchReachable (a : NativeArtifact) : Core → Prop where
  | launch {n} (opened : authorize a = some n) (r : Regs) (cf : Bool) (arg : BitVec 32) :
      FetchReachable a (.run 0 r cf arg)
  | advance {before after mem retry} (path : FetchReachable a before)
      (reads : Mapped a mem)
      (step : fetchStep (Elf.entry a.elf) mem before = some (retry, after)) :
      FetchReachable a after

theorem fetch_refines {q : Core} (path : FetchReachable a q) (env : AdmittedEnvironment) :
    ∃ s, NativeReachable env a s ∧ project s = q := by
  induction path with
  | launch opened r c arg => exact ⟨_, .launch opened r c arg, rfl⟩
  | advance _ reads step ih =>
    obtain ⟨s, prior, rfl⟩ := ih
    rcases (native_safe prior).2.1 with rfl | ⟨v, go⟩
    · contradiction
    rw [fetch_step prior reads go] at step
    cases Option.some.inj step
    exact ⟨_, .advance prior go, rfl⟩

theorem mapped_progress {q : Core} (path : FetchReachable a q) :
    NativeAdmitted a ∧ (q = .exited ∨ ∃ next, ∀ m, Mapped a m →
      fetchStep (Elf.entry a.elf) m q = some (false, next)) := by
  obtain ⟨s, prior, rfl⟩ := fetch_refines path .arbitrary
  refine ⟨(execution_admitted prior).1, ?_⟩
  rcases (native_safe prior).2.1 with rfl | ⟨v, go⟩
  · exact .inl rfl
  · exact .inr ⟨_, fun _ reads => fetch_step prior reads go⟩

#print axioms fetch_step
#print axioms mapping_exists
#print axioms fetch_refines
#print axioms mapped_progress

end Omega.Synchronization.X64
