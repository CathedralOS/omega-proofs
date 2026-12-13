import PsiAdmission

namespace Omega.Synchronization.Psi

-- Each line of the independent reference is one worker. The terminal
-- "return" is mandatory, even when the worker has no other instructions.
private def parseOp (token : String) : Option Op := do
  let [name, arg] := token.splitOn ":" | none
  let id ← arg.toNat?
  guard (1 ≤ id ∧ id ≤ 15 ∧ toString id = arg)
  match name with
  | "acquire" => return .acquire id
  | "release" => return .release id
  | "complete" => return .publish id
  | "wait" => return .wait id
  | _ => none

private def parseRow (line : String) : Option (List Op) := do
  let tokens := line.splitOn " "
  guard (tokens.length ≤ 64 ∧ tokens.getLast? = some "return")
  tokens.dropLast.mapM parseOp

def reference? (data : ByteArray) : Option Rows := do
  let text ← String.fromUTF8? data
  let lines := text.splitOn "\n"
  let rows := if lines.getLast? = some "" then lines.dropLast else lines
  guard (1 ≤ rows.length ∧ rows.length ≤ 16)
  rows.mapM parseRow


-- The standalone host and the file runner share this pre-execution gate.
def admitCompact (source image ranks : ByteArray) : Option Executable :=
  if source.size > 16384 || image.size > 2073 || ranks.size != 15 then none
  else (reference? source).bind fun rows => load rows image.data.toList ranks.data.toList

def runBytes (source image ranks : ByteArray) : Option Nat := do
  let p ← admitCompact source image ranks
  let _ ← execute (program p.code)
  return p.code.length

theorem compact_exact {source image ranks : ByteArray} {p : Executable}
    (ok : admitCompact source image ranks = some p) :
    reference? source = some p.code ∧ encode p.code = image.data.toList ∧
      p.certificate = ranks.data.toList ∧ admitted p := by
  unfold admitCompact at ok
  split at ok <;> try contradiction
  obtain ⟨rows, parsed, loaded⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨same, bytes, cert, valid⟩ := validated loaded
  exact ⟨by rw [same, parsed], bytes, cert, valid⟩

-- A maximal schedule cannot stall early or advance forever. A host
-- suspension is outside the relation, which contains actual guest steps.
theorem omega_compact_deadlock_free {source image ranks : ByteArray} {p : Executable}
    (ok : admitCompact source image ranks = some p) :
    runBytes source image ranks = some p.code.length ∧
    (∀ s, Reachable p s → ¬ InternalDeadlock s ∧
      ((∀ i, next? s i = none) → ∀ i, finished (s i) = true)) ∧
    (∀ states : Nat → State p.code.length,
      ¬ ∀ k, ∃ i t, next? (states k) i = some t ∧ states (k+1) = update (states k) i t) := by
  have valid := (compact_exact ok).2.2.2
  obtain ⟨s, done, _⟩ := omega_completes p valid
  refine ⟨by simp [runBytes, ok, done], ?_, scheduler_terminates⟩
  intro state path
  have safe := omega_deadlock_free p valid state path
  refine ⟨safe, ?_⟩
  intro terminal i
  cases pending : finished (state i) with
  | true => rfl
  | false =>
    obtain ⟨j, t, step⟩ := progress safe ⟨i, pending⟩
    rw [terminal] at step
    contradiction

theorem runBytes_sound {source image ranks : ByteArray} {count : Nat}
    (success : runBytes source image ranks = some count) :
    ∃ p : Executable, reference? source = some p.code ∧ p.code.length = count ∧
      encode p.code = image.data.toList ∧ p.certificate = ranks.data.toList ∧ admitted p ∧
      (∀ s, Reachable p s → ¬ InternalDeadlock s) ∧
      ∃ s, execute (program p.code) = some s ∧ Reachable p s ∧ ∀ i, finished (s i) = true := by
  cases ok : admitCompact source image ranks with
  | none => simp [runBytes, ok] at success
  | some p =>
    obtain ⟨same, bytes, cert, valid⟩ := compact_exact ok
    rw [(omega_compact_deadlock_free ok).1] at success
    exact ⟨p, same, Option.some.inj success, bytes, cert, valid, omega_deadlock_free p valid,
      omega_completes p valid⟩

#print axioms compact_exact
#print axioms omega_compact_deadlock_free
#print axioms runBytes_sound
end Omega.Synchronization.Psi
