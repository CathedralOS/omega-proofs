import PsiRawGuard
import PsiClosure

namespace Omega.Synchronization.Psi.V3

-- Necessary header checks only. Ignoring the remaining fields gives the
-- raw loader more choices. Index 3 distinguishes PSITERM from PSISYNC and
-- PSICERT. Index 10 is the low byte of the recomputed wire vocabulary.
def RawHeader (image : Bytes) (m : RawGuard.Module) : Prop :=
  image[3]? = some 84 ∧ image[10]? = some (RawGuard.vocabulary m).toUInt8

-- Likewise for PSIART or its bare Rust PSITERM 323 semantic section.
def RustHeader (image : Bytes) : Prop :=
  image[3]? = some 65 ∨ (image[3]? = some 84 ∧ image[8]? = some 67)

private theorem separate {bytes : Bytes}
    (marker : bytes[3]? = some 83 ∨ bytes[3]? = some 67 ∨
      (bytes[3]? = some 84 ∧ bytes[8]? = some 65 ∧ bytes[10]? = some 144)) :
    ¬ RustHeader bytes ∧ ∀ m, RawHeader bytes m → RawGuard.ordinary m = false := by
  constructor
  · unfold RustHeader
    -- Saved synchronization images have PSITERM magic, never PSIART.
    grind
  · intro m h
    cases ok : RawGuard.ordinary m with
    | false => rfl
    | true =>
      simp only [RawGuard.ordinary, Bool.and_eq_true, beq_iff_eq] at ok
      simp [RawHeader, ok.2] at h
      grind

theorem routes_disjoint {p : ProductionArtifact} (ok : productionAdmitted p) :
    ¬ RustHeader p.input.image.data.toList ∧
    ∀ m, RawHeader p.input.image.data.toList m → RawGuard.ordinary m = false := by
  obtain ⟨k, bound⟩ := ok
  have same := (start_safe (start_exact.mpr bound)).1
  apply separate
  unfold Identity at same
  split at same
  · obtain ⟨_, _, bytes, _⟩ := same
    rw [← bytes]
    exact .inl rfl
  · obtain ⟨_, _, bytes, _⟩ := same
    rw [← bytes]
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · obtain ⟨_, _, bytes, _⟩ := same
    rw [← bytes]
    exact .inl rfl

theorem evidence_disjoint (p : Payload) (r : Bytes) :
    ¬ RustHeader (certificate p r) ∧ ∀ m, ¬ RawHeader (certificate p r) m := by
  have tag : (certificate p r)[3]? = some 67 := rfl
  simp [RustHeader, RawHeader, tag]

theorem raw_exclusion {p : ProductionArtifact} {env : AdmittedEnvironment} {s : Snapshot}
    (path : ProductionReachable env p s) {m : RawGuard.Module}
    (decoded : RawHeader p.input.image.data.toList m) :
    RawGuard.ordinary m = false ∧ ∀ observes analyze, RawGuard.bounded m observes analyze = false := by
  have denied := (routes_disjoint (execution_admitted path)).2 m decoded
  exact ⟨denied, by simp [RawGuard.bounded, denied]⟩

-- Independently of ANY certificate or predicate about how a table was
-- constructed, no raw route can run even one live synchronization row.
theorem raw_gate_clear {m : RawGuard.Module} {other build obs analysis : Bool}
    {index : Nat} {route : RawGuard.Gate}
    (ok : RawGuard.gate m other build obs analysis index route = true) :
    (∀ i, 0 < i → i ≤ m.ops.toNat → RawGuard.plain m i) ∧
    (∀ p : ProductionArtifact, RawHeader p.input.image.data.toList m → ¬ productionAdmitted p) := by
  have clear := RawGuard.gate_ordinary ok
  refine ⟨fun _ lo hi => RawGuard.ordinary_live clear lo hi, ?_⟩
  intro p decoded admitted
  have denied := (routes_disjoint admitted).2 m decoded
  simp [clear] at denied

-- The shared interpreter resume loop is callable without startup.
-- Admission is disjoint even for an arbitrary supplied frame and mode.
theorem no_raw_resume {m : RawGuard.Module} {build : Bool} {mode : RawGuard.Mode}
    (ran : RawGuard.resumeGate m build mode = true) :
    (∀ i, 0 < i → i ≤ m.ops.toNat → RawGuard.plain m i) ∧
    (∀ p : ProductionArtifact, RawHeader p.input.image.data.toList m → ¬ productionAdmitted p) := by
  simp only [RawGuard.resumeGate, Bool.and_eq_true] at ran
  exact raw_gate_clear (other := true) (build := build) (obs := false) (analysis := false)
    (index := 0) (route := .resume) (by simp [RawGuard.gate, ran.2])

#print axioms no_raw_resume
#print axioms raw_gate_clear
#print axioms routes_disjoint
#print axioms evidence_disjoint
#print axioms raw_exclusion
end Omega.Synchronization.Psi.V3
