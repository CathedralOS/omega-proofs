import PsiMachine
import PsiFetch

namespace Omega.Synchronization.Psi

-- The decoder can return arbitrary bytes. Its only authority is to propose a
-- complete instruction stream before execution. There is no resume protocol.
def dispatch (source image ranks : ByteArray) (proposal : Bytes) : Option (List Op) := do
  let _ ← validateBytes source image ranks
  guard (fetchCompact image.data.toList = proposal)
  let [row] ← decode proposal | none
  return row

variable {source image ranks : ByteArray} {proposal : Bytes} {row : List Op}

-- The saved bytes suffice to recover every admitted instruction, independently
-- of the optional external decoder and of any observation of execution.
theorem admitted_fetch (ok : validateBytes source image ranks = some row) :
    fetchCompact image.data.toList = encode [row] ∧
    decode (fetchCompact image.data.toList) = some [row] := by
  obtain ⟨_, same, valid, _⟩ := saved_refines ok
  have good : wellFormed [row] = true := by
    simp only [admitted, check, Bool.and_eq_true] at valid
    exact valid.1.1
  rw [← same, fetch_exact valid, roundtrip good]
  exact ⟨rfl, rfl⟩

theorem dispatch_exact :
    dispatch source image ranks proposal = some row ↔
    validateBytes source image ranks = some row ∧ proposal = encode [row] := by
  cases ok : validateBytes source image ranks with
  | none => simp [dispatch, ok]
  | some r =>
    obtain ⟨same, dec⟩ := admitted_fetch ok
    rw [same] at dec
    by_cases equal : proposal = encode [r]
    · subst proposal
      simp [dispatch, ok, same, dec, guard]
      grind
    · simp [dispatch, ok, same, guard, failure, Ne.symm equal]
      grind

-- This is the only production executor for the saved synchronization
-- vocabulary. No host code is called between admission and return.
def executeSaved (source image ranks : ByteArray) (proposal : Bytes) : Option Nat := do
  let row ← dispatch source image ranks proposal
  guard (runMachine row)
  return row.length

theorem executeSaved_exact {count : Nat} :
    executeSaved source image ranks proposal = some count ↔
      ∃ row, validateBytes source image ranks = some row ∧
        proposal = encode [row] ∧ row.length = count := by
  cases d : dispatch source image ranks proposal with
  | none =>
    simp only [executeSaved, d]
    grind [dispatch_exact]
  | some r =>
    obtain ⟨ok, same⟩ := dispatch_exact.mp d
    have done := runMachine_complete (saved_refines ok).2.2.1
    simp [executeSaved, d, guard, done]
    grind

-- The host makes one finite choice before entry. No hypothesis about
-- the external decoder's correctness is needed for safety.
inductive DecoderResult where
  | internal
  | external (status : UInt32) (output : ByteArray)

def enter (source image ranks : ByteArray) : DecoderResult → Option Nat
  | .internal => executeSaved source image ranks (fetchCompact image.data.toList)
  | .external status output =>
    if status = 0 ∧ output.size ≤ 138 then executeSaved source image ranks output.data.toList
    else none

theorem external_exact {status : UInt32} {output : ByteArray} {count : Nat} :
    enter source image ranks (.external status output) = some count ↔
      status = 0 ∧ ∃ row, validateBytes source image ranks = some row ∧
        output.data.toList = encode [row] ∧ row.length = count := by
  rw [enter]
  split
  · rename_i checked
    rw [executeSaved_exact, and_iff_right checked.1]
  · rename_i denied
    refine iff_of_false (by simp) ?_
    rintro ⟨exitOk, r, ok, exactImage, _⟩
    have fits := (admitted_fits (saved_refines ok).2.2.1).2.2.2.1
    rw [← exactImage, Array.length_toList] at fits
    exact denied ⟨exitOk, fits⟩

theorem mandatory_admission {host : DecoderResult} {count : Nat}
    (ran : enter source image ranks host = some count) :
    ∃ row, validateBytes source image ranks = some row ∧
      admitted ⟨[row], ranks.data.toList⟩ ∧ row.length = count := by
  cases host with
  | internal =>
    obtain ⟨r, ok, _, length⟩ := executeSaved_exact.mp ran
    exact ⟨r, ok, (saved_refines ok).2.2.1, length⟩
  | external =>
    obtain ⟨_, r, ok, _, length⟩ := external_exact.mp ran
    exact ⟨r, ok, (saved_refines ok).2.2.1, length⟩

-- Quantify over all machine states from admission alone. In particular,
-- success of the interpreter is a conclusion, never a hypothesis.
theorem omega_production_deadlock_free (ok : validateBytes source image ranks = some row) :
    enter source image ranks .internal = some row.length ∧
    (∀ proposal, dispatch source image ranks proposal = some row ↔ proposal = encode [row]) ∧
    (∀ m, MachineReaches row m →
      (∃ s : State 1, Reaches (program [row]) s ∧ m.tables = flags (s 0) ∧
        (s 0).code = row.drop m.pc ∧ ¬ InternalDeadlock s) ∧
      ((∃ u, machineStep row m = .advance u) ∨ machineStep row m = .returned) ∧
      runFrom row m (row.length - m.pc) = true) ∧
    (∀ seq : Nat → MachineState,
      ¬ ∀ i, machineStep row (seq i) = .advance (seq (i+1))) := by
  have accepted := (saved_refines ok).2.2.1
  refine ⟨executeSaved_exact.mpr ⟨row, ok, (admitted_fetch ok).1, rfl⟩,
    fun _ => by rw [dispatch_exact]; simp [ok], ?_, machine_terminates row⟩
  intro m reached
  obtain ⟨related, progress⟩ := machine_safe accepted m reached
  exact ⟨related, progress, runFrom_complete accepted reached⟩

#print axioms admitted_fetch
#print axioms dispatch_exact
#print axioms executeSaved_exact
#print axioms external_exact
#print axioms mandatory_admission
#print axioms omega_production_deadlock_free
end Omega.Synchronization.Psi
