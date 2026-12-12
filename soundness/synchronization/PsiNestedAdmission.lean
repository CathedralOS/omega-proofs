import PsiNestedImage
import PsiNestedOwnership
import PsiNestedSafety
import PsiNestedRuntime

namespace Omega.Synchronization.Psi.Nested

-- Read the independent textual reference right to left. Every constructor
-- consumes its required children. Exactly one tree must remain per worker.
private def build (trees : List Code) (token : String) : Option (List Code) := do
  if token = "return" then return .ret :: trees
  let [name, arg] := token.splitOn ":" | none
  let x ← arg.toNat?
  guard (1 ≤ x ∧ x ≤ 15 ∧ toString x = arg)
  let a :: tail := trees | none
  match name with
  | "acquire" => return .acquire x a :: tail
  | "release" => return .release x a :: tail
  | "complete" => return .publish x a :: tail
  | "wait" => return .wait x a :: tail
  | _ =>
    let b :: rest := tail | none
    match name with
    | "try" => return .attempt x a b :: rest
    | "callback" => return .callback x a b :: rest
    | "irq" => return .irq x a b :: rest
    | _ => none

private def worker? (line : String) : Option Code := do
  let tokens := line.splitOn " "
  guard (tokens.length ≤ 64)
  let [tree] ← tokens.reverse.foldlM build [] | none
  return tree

def reference? (source : ByteArray) : Option (List Code) := do
  let text ← String.fromUTF8? source
  let lines := text.splitOn "\n"
  let rows := if lines.getLast? = some "" then lines.dropLast else lines
  guard (1 ≤ rows.length ∧ rows.length ≤ 16)
  rows.mapM worker?

def program (rows : List Code) : Program rows.length := rows.get

-- Execution consumes the decoded trees, with equality checked against a
-- separate source. No v1 fallback and no path-specific success witness.
def admit (source image cert : ByteArray) : Option (List Code) := do
  guard (source.size ≤ 16384 ∧ image.size ≤ 2073 ∧ cert.size = 15)
  let rows ← decode image.data.toList
  guard (reference? source = some rows)
  guard (check (rank cert.data.toList) (program rows))
  return rows

def run (source image cert : ByteArray) (deliver : Bool) : Option Nat := do
  let rows ← admit source image cert
  let _ ← execute (program rows) deliver
  return rows.length

variable {source image cert : ByteArray} {rows : List Code}

theorem admit_exact :
    admit source image cert = some rows ↔
      (source.size ≤ 16384 ∧ image.size ≤ 2073 ∧ cert.size = 15) ∧
      wellFormed rows = true ∧ encode rows = image.data.toList ∧
      reference? source = some rows ∧ check (rank cert.data.toList) (program rows) = true := by
  cases parse : decode image.data.toList with
  | none =>
    simp [admit, parse, guard, failure]
    grind [decode_exact]
  | some r =>
    have accepted := decode_exact.mp parse
    simp only [admit, parse, guard, failure, bind, Option.bind, pure]
    split <;> simp <;> grind [decode_exact]

theorem mandatory_admission {d : Bool} {count : Nat}
    (result : run source image cert d = some count) :
    ∃ rows, admit source image cert = some rows ∧ rows.length = count := by
  unfold run at result
  obtain ⟨rows, ok, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨rows, ok, Option.some.inj same⟩

-- Delivery may change at every step of the reachability relation. The
-- last conjunct is a separate completion result for either concrete driver.
theorem omega_nested_deadlock_free (input : admit source image cert = some rows) :
    (∀ s, Reaches (program rows) s →
      Ownership.Exclusive s ∧ ¬ InternalDeadlock s ∧
      (∀ g, (∀ i k, g i k → FrameBlocked s g i k) → ∀ i k, ¬ g i k) ∧
      (∀ d, (∀ i, next? s i d = none) → ∀ i, finished (s i) = true)) ∧
    (∀ states : Nat → State rows.length,
      ¬ ∀ k, ∃ i t d, next? (states k) i d = some t ∧ states (k+1) = update (states k) i t) ∧
    (∀ d, run source image cert d = some rows.length) := by
  have ok := (admit_exact.mp input).2.2.2.2
  refine ⟨?_, scheduler_terminates, ?_⟩
  · intro s path
    refine ⟨Ownership.exclusive path, deadlock_free ok path, no_blocked_frames ok path, ?_⟩
    intro d halt i
    cases pending : finished (s i) with
    | true => rfl
    | false =>
      obtain ⟨j, t, enabled⟩ := progress d ok path ⟨i, pending⟩
      rw [halt] at enabled
      contradiction
  · intro d
    obtain ⟨_, done, _⟩ := completes (p := program rows) d (fun _ path => progress d ok path)
    simp [run, input, done]

set_option format.width 180 in
#print axioms admit_exact
set_option format.width 180 in
#print axioms mandatory_admission
set_option format.width 180 in
#print axioms omega_nested_deadlock_free
end Omega.Synchronization.Psi.Nested
