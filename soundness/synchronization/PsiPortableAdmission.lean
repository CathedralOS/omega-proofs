import PsiPortable
import PsiPortableCalls

namespace Omega.Synchronization.Psi.Portable

-- One line per retained machine in wire ID order, including unreachable
-- declarations. Reference equality prevents substitution of a different
-- safe call graph. All calls and returns are explicit.
def reference (graph : Graph) : ByteArray :=
  (String.join (graph.map fun calls =>
    String.join (calls.map fun id => s!"call:{id} ") ++ "return\n")).toUTF8

def admit (source artifact : ByteArray) : Option Graph := do
  let graph ← project artifact
  if certify graph = true ∧ reference graph = source then some graph else none

def runArtifact (source artifact : ByteArray) : Bool :=
  match admit source artifact with
  | none => false
  | some graph => execute graph

variable {source artifact : ByteArray} {graph : Graph}

theorem admit_exact :
    admit source artifact = some graph ↔
      project artifact = some graph ∧ certify graph = true ∧ reference graph = source := by
  cases read : project artifact with
  | none => simp [admit, read]
  | some g =>
    simp [admit, read]
    grind

-- A projected worker contains no blocking instructions. Even a bad call
-- target could strand the stack, so every reachable frame must advance
-- or return. There is no callback, provider dispatch or host effect.
theorem portable_safe (ok : admit source artifact = some graph) :
    (∀ stack, Reaches graph stack →
      (∃ after, step graph stack = .advance after) ∨ step graph stack = .returned) ∧
    (∀ states : Nat → Stack, Reaches graph (states 0) →
      ¬ ∀ i, step graph (states i) = .advance (states (i+1))) ∧
    runArtifact source artifact = true := by
  have valid := (admit_exact.mp ok).2.1
  exact ⟨fun _ => progress valid, terminates valid, by simp [runArtifact, ok, execute_complete valid]⟩

theorem mandatory_admission (ran : runArtifact source artifact = true) :
    ∃ graph, project artifact = some graph ∧ certify graph = true ∧ reference graph = source := by
  cases ok : admit source artifact with
  | none => simp [runArtifact, ok] at ran
  | some graph => exact ⟨graph, admit_exact.mp ok⟩

set_option format.width 180 in
#print axioms admit_exact
set_option format.width 180 in
#print axioms portable_safe
set_option format.width 180 in
#print axioms mandatory_admission
end Omega.Synchronization.Psi.Portable
