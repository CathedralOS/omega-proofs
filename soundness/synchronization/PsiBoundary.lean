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


-- Pure boundary called by the file runner. Every failure is terminal.
def runBytes (source image ranks : ByteArray) : Option Nat :=
  if source.size > 16384 || image.size > 2073 || ranks.size != 15 then none
  else
    match reference? source with
    | none => none
    | some rows =>
      if launch rows image.data.toList ranks.data.toList then some rows.length else none

theorem runBytes_sound {source image ranks : ByteArray} {count : Nat}
    (success : runBytes source image ranks = some count) :
    ∃ p : Executable, reference? source = some p.code ∧ p.code.length = count ∧
      encode p.code = image.data.toList ∧ p.certificate = ranks.data.toList ∧ admitted p ∧
      (∀ s, Reachable p s → ¬ InternalDeadlock s) ∧
      ∃ s, execute (program p.code) = some s ∧ Reachable p s ∧ ∀ i, finished (s i) = true := by
  unfold runBytes at success
  split at success
  · contradiction
  cases src : reference? source with
  | none => simp [src] at success
  | some rows =>
    simp [src] at success
    obtain ⟨p, validatedImage, same, bytes, cert, safe, done⟩ :=
      (launch_iff _ _ _).mp success.1
    exact ⟨p, by rw [same], by rw [same, success.2], bytes, cert,
           (validated validatedImage).2.2.2, safe, done⟩

#print axioms runBytes_sound
end Omega.Synchronization.Psi
