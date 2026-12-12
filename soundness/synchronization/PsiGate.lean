import PsiCertificate

namespace Omega.Synchronization.Psi.V3

-- Issuance does not start the guest. The runner never issues on a miss.
def issue (input : Payload) (ranks : Bytes) : Option Bytes := do
  guard (input.generation.size = 16 ∧ ranks.length = 15)
  let _ ← loadKernel input ranks
  return certificate input ranks

-- Only the 15 proposed ranks are taken from the envelope. Every other byte
-- is reconstructed from the independent inputs and compared before entry.
def start (p : ProductionArtifact) : Option Kernel := do
  let evidence ← p.evidence
  let ranks := (evidence.drop 8).take 15
  guard (p.input.generation.size = 16 ∧ ranks.length = 15)
  let kernel ← loadKernel p.input ranks
  guard (evidence = certificate p.input ranks)
  return kernel

def Bound (p : ProductionArtifact) (k : Kernel) : Prop :=
  ∃ ranks, p.input.generation.size = 16 ∧ ranks.length = 15 ∧
    p.evidence = some (certificate p.input ranks) ∧ loadKernel p.input ranks = some k

def productionAdmitted (p : ProductionArtifact) := ∃ k, Bound p k

variable {p q : ProductionArtifact} {k : Kernel}

private theorem recover (i : Payload) (r : Bytes) (len : r.length = 15) :
    ((certificate i r).drop 8).take 15 = r := by
  simp only [certificate, header, List.cons_append, List.nil_append, List.drop_succ_cons,
    List.drop_zero]
  rw [List.take_append_of_le_length (Nat.le_of_eq len.symm), ← len, List.take_length]

theorem start_exact : start p = some k ↔ Bound p k := by
  constructor
  · intro h
    unfold start at h
    obtain ⟨e, present, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, lengths, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨value, loaded, last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_, bound, result⟩ := Option.bind_eq_some_iff.mp last
    simp [guard, failure] at lengths bound
    refine ⟨_, ?_, ?_, present.trans (congrArg some ?_), loaded.trans result⟩
    all_goals grind
  · rintro ⟨r, gen, len, evidence, loaded⟩
    simp only [start, evidence, bind, Option.bind, recover _ _ len, gen, len, loaded]; rfl

theorem issue_exact {input : Payload} {r evidence : Bytes} :
    issue input r = some evidence ↔
      input.generation.size = 16 ∧ r.length = 15 ∧ evidence = certificate input r ∧
      productionAdmitted ⟨input, some evidence⟩ := by
  by_cases lengths : input.generation.size = 16 ∧ r.length = 15
  · cases ok : loadKernel input r with
    | some value =>
      have accepted : productionAdmitted ⟨input, some (certificate input r)⟩ :=
        ⟨value, r, lengths.1, lengths.2, rfl, ok⟩
      simp [issue, guard, lengths.1, lengths.2, ok]
      grind
    | none =>
      simp [issue, guard, lengths.1, lengths.2, ok]
      rintro rfl ⟨value, bound⟩
      have admission := start_exact.mpr bound
      simp only [start, bind, Option.bind, recover _ _ lengths.2, lengths.1, lengths.2, ok] at admission
      contradiction
  · simp [issue, guard, lengths, failure]
    grind

theorem no_substitution (same : p.evidence = q.evidence)
    (first : productionAdmitted p) (second : productionAdmitted q) : p.input = q.input := by
  obtain ⟨_, r, gen, len, a, _⟩ := first
  obtain ⟨_, t, other, len', b, _⟩ := second
  exact (certificate_injective gen other len len'
    (Option.some.inj (a.symm.trans (same.trans b)))).1

theorem start_safe (ok : start p = some k) :
    Identity p.input k ∧ ∃ r, Nested.check (rank r) k.program = true := by
  obtain ⟨r, _, _, _, loaded⟩ := start_exact.mp ok
  exact ⟨(loaded_exact loaded).1, r, (loaded_exact loaded).2⟩

#print axioms start_exact
#print axioms issue_exact
#print axioms no_substitution
#print axioms start_safe
end Omega.Synchronization.Psi.V3
