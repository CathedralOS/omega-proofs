import PsiArgumentCursor
import PsiSerialDispatch

namespace Omega.Synchronization.Compiler.ArgumentCursor

-- A serial installation has one active adapter call. Its per-installation
-- cursor table is private. The multi-caller leaf theorem does not assume this.
def Private (s : State) (i : Nat) := ∀ j, j ≠ i → s j = .idle

private def budget (spare : Nat) := (limit - spare + 1) * (2 * limit + 4)

def remaining : Phase → Nat
  | .idle => 0
  | .waiting (.open spare) => budget spare
  | .waiting _ => budget limit
  | .allocating capacity => budget capacity + 1
  | .inside n .returned => n + 1
  | .inside n (.allocate capacity) => budget capacity + n + 2

theorem decreases {s i t poison table} (busy : s i ≠ .idle) (act : Step poison table s i t) :
    remaining (t i) < remaining (s i) := by
  cases act with
  | request ready _ => contradiction
  | @acquire op healthy pending available =>
    have bound := table.bound
    have plan := table.plan op
    generalize table.after op = next at *
    simp only [put, ite_true, pending]
    cases plan with
    | finish =>
      cases op <;> simp [remaining, work, budget, limit] at * <;> omega
    | grow full room larger =>
      have smaller := (growth (.grow full room larger)).2
      simp [remaining, work, budget, limit] at *
      omega
  | @poisoned op _ pending _ =>
    rw [pending]
    cases op <;> simp [put,remaining,budget,limit] <;> omega
  | @metadata _ next held => cases next <;> simp [put,held,remaining] <;> omega
  | @unlock next held => cases next <;> simp [put,held,resume,remaining] <;> omega
  | allocated ready => simp [put,ready,remaining]

-- This is a tree of ALL completions, with progress at every intermediate
-- node. Allocation outside the lock, reacquisition, and poison are included.
inductive Completes (i : Nat) : State → Prop where
  | done (idle : s i = Phase.idle) : Completes i s
  | progress (active : s i ≠ Phase.idle)
      (enabled : ∀ poison table, ∃ t, Step poison table s i t)
      (next : ∀ poison table t, Step poison table s i t → Completes i t) : Completes i s

theorem serial {s i} (alone : Private s i) : Completes i s := by
  by_cases idle : s i = .idle
  · exact .done idle
  refine .progress idle ?_ ?_
  · intro poison table
    apply Classical.byContradiction
    intro stuck
    apply no_closed_wait poison table s
    refine ⟨(· = i), ⟨i,rfl⟩, ?_⟩
    rintro _ rfl
    refine ⟨idle,stuck,?_⟩
    rintro j ⟨n,r,holding⟩
    apply Classical.byContradiction
    intro different
    rw [alone j different] at holding
    contradiction
  · intro poison table t act
    apply serial
    intro j diff
    cases act <;> simp [put, diff, alone j diff]
termination_by remaining (s i)
decreasing_by exact decreases idle act

-- A completed call returns a value (including negative descriptor
-- errors) or the host rejects it. A missing continuation is internal.
noncomputable def outcome (s : State) (i : Nat) (rejected : Bool) : Serial.State :=
  open Classical in
  if Completes i s then
    if rejected then .finished else .running
  else .internal

theorem dispatch (env : Serial.Environment) {s i} (alone : Private s i) (rejected : Bool) :
    Serial.targets env (Serial.decode (38,11)) (outcome s i rejected) := by
  cases rejected <;> simp [outcome, serial alone, Serial.targets, Serial.decode]

#print axioms decreases
#print axioms serial
#print axioms dispatch

end Omega.Synchronization.Compiler.ArgumentCursor
