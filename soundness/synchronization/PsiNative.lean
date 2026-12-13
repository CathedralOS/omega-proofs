import PsiNativeGate

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

abbrev AdmittedEnvironment := V3.AdmittedEnvironment

-- All initial register contents, including CF, are allowed. No imported
-- continuation, externally supplied entry offset or trace premise.
inductive NativeReachable (env : AdmittedEnvironment) (a : NativeArtifact) : CPU → Prop where
  | launch {n} (opened : authorize a = some n) (r : Regs) (cf : Bool) (arg : BitVec 32) :
      NativeReachable env a (.run [] ((a.elf.drop 120).take n) r cf arg)
  | advance {s v retry} (path : NativeReachable env a s)
      (step : tick s = some (retry, v)) : NativeReachable env a v

variable {env : AdmittedEnvironment} {a : NativeArtifact} {s : CPU}

theorem execution_admitted (path : NativeReachable env a s) :
    NativeAdmitted a ∧ V3.productionAdmitted a.psi := by
  induction path with
  | launch opened =>
    obtain ⟨row, cert, _⟩ := authorize_exact.mp opened
    exact ⟨⟨row, cert⟩, _, cert.2.1⟩
  | advance _ _ ih => exact ih

theorem reachable_iff : (∃ s, NativeReachable env a s) ↔ NativeAdmitted a := by
  constructor
  · rintro ⟨_, path⟩
    exact (execution_admitted path).1
  · rintro ⟨row, cert⟩
    exact ⟨_, .launch (authorize_exact.mpr ⟨row, cert, rfl⟩) ⟨0, 0⟩ false 0⟩

theorem stale_rejected {b : NativeArtifact} (old : NativeAdmitted a)
    (same : a.psi.evidence = b.psi.evidence) (changed : a ≠ b) :
    ¬ NativeReachable env b s := by
  intro path
  obtain ⟨row, _, bound, ref, _, _, elf⟩ := old
  obtain ⟨⟨other, _, _, ref', _, _, elf'⟩, accepted⟩ := execution_admitted path
  have ident := V3.no_substitution same ⟨_, bound⟩ accepted
  rw [ident, ref'] at ref
  have := (List.cons.inj (Option.some.inj ref)).1
  subst other
  rcases a with ⟨⟨_, _⟩, _⟩
  rcases b with ⟨⟨_, _⟩, _⟩
  simp_all

theorem missing_rejected (missing : a.psi.evidence = none) : ¬ NativeReachable env a s := by
  intro path
  obtain ⟨_, _, _, _, present, _⟩ := (execution_admitted path).2
  simp [missing] at present

theorem refinement (path : NativeReachable env a s) :
    ∃ t, V3.ProductionReachable env a.psi (snapshot t) ∧ Sim s t := by
  induction path with
  | launch opened r cf arg =>
    obtain ⟨row, cert, rfl⟩ := authorize_exact.mp opened
    rw [(certified_bytes cert).2.1]
    have start : V3.ProductionReachable env a.psi (snapshot (first row)) := by
      have initial := V3.ProductionReachable.launch (env := env) (V3.start_exact.mpr cert.2.1)
      have eq : Nested.initial (V3.straight [row]).program =
          fun _ => Nested.embedThread (first row) := by
        funext i
        rw [show i = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ i 0]
        rfl
      rw [eq] at initial
      exact initial
    exact ⟨_, start, simulate start cert.2.2.2.1 r cf arg⟩
  | advance _ step ih =>
    obtain ⟨t, reached, sim⟩ := ih
    cases sim with
    | exit => contradiction
    | next _ go move rest =>
      rw [go] at step
      cases Option.some.inj step
      refine ⟨_, ?_, rest⟩
      rcases move with rfl | commit
      · exact reached
      · exact source_advance reached commit

theorem native_safe (path : NativeReachable env a s) :
    (∃ t, V3.ProductionReachable env a.psi (snapshot t) ∧ Matches t s ∧ t.held.Nodup) ∧
    (s = .exited ∨ ∃ v, tick s = some (false, v)) ∧ ¬ InternalDeadlock s := by
  obtain ⟨t, reached, sim⟩ := refinement path
  have unique := source_unique reached
  cases sim with
  | exit done => exact ⟨⟨_, reached, .exit done, unique⟩, .inl rfl, fun d => d.1 rfl⟩
  | next same go =>
    exact ⟨⟨_, reached, same, unique⟩, .inr ⟨_, go⟩, fun d => d.2 ⟨_, go⟩⟩

theorem native_deadlock_free (artifact : NativeArtifact) (_h : NativeAdmitted artifact)
    (env : AdmittedEnvironment) :
    ∀ s, NativeReachable env artifact s → ¬ InternalDeadlock s :=
  fun _ path => (native_safe path).2.2

#print axioms execution_admitted
#print axioms reachable_iff
#print axioms stale_rejected
#print axioms missing_rejected
#print axioms refinement
#print axioms native_safe
#print axioms native_deadlock_free
end Omega.Synchronization.X64
