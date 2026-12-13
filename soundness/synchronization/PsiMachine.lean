import PsiSaved

namespace Omega.Synchronization.Psi

structure MachineState where
  pc : Nat
  tables : Flags

inductive Outcome where
  | advance (after : MachineState)
  | returned
  | blocked
  | fault

def entryState : MachineState := ⟨0, emptyFlags⟩

-- The implicit unit return is the only instruction at row.length.
-- A missing instruction elsewhere is a fault, never a successful exit.
def machineStep (row : List Op) (m : MachineState) : Outcome :=
  if inside : m.pc < row.length then
    let op := row[m.pc]
    if 1 ≤ operand op ∧ operand op ≤ 15 then
      match flagStep m.tables op with
      | some f => .advance ⟨m.pc + 1, f⟩
      | none => .blocked
    else .fault
  else if m.pc = row.length then
    if (List.range 16).all fun x => !m.tables.held x then .returned else .blocked
  else .fault

inductive MachineReaches (row : List Op) : MachineState → Prop where
  | start : MachineReaches row entryState
  | step {m u : MachineState} (before : MachineReaches row m)
      (advance : machineStep row m = .advance u) : MachineReaches row u

-- One unit of fuel per remaining operation. Even with zero fuel we
-- inspect the return and check for leaked locks.
def runFrom (row : List Op) (m : MachineState) (fuel : Nat) : Bool :=
  match machineStep row m with
  | .returned => true
  | .blocked | .fault => false
  | .advance u =>
    match fuel with
    | 0 => false
    | k + 1 => runFrom row u k
termination_by fuel

def runMachine (row : List Op) : Bool := runFrom row entryState row.length

variable {row : List Op} {cert : Bytes} {m u : MachineState}

private theorem advanced (step : machineStep row m = .advance u) :
    ∃ inside : m.pc < row.length,
      u.pc = m.pc + 1 ∧ flagStep m.tables row[m.pc] = some u.tables := by
  unfold machineStep at step
  split at step
  · rename_i inside
    dsimp only at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact ⟨inside, rfl, by assumption⟩
  · split at step <;> try contradiction
    split at step <;> contradiction

private theorem pc_bounded (path : MachineReaches row m) : m.pc ≤ row.length := by
  cases path with
  | start => exact Nat.zero_le _
  | step _ step =>
    obtain ⟨inside, pc, _⟩ := advanced step
    rw [pc]
    exact inside

-- Relate the entire concrete execution to a single abstract path. Each
-- advance consumes exactly the operation at pc, with no silent moves.
structure Corresponds (row : List Op) (m : MachineState) (s : State 1) : Prop where
  reached : Reaches (program [row]) s
  same : m.tables = flags (s 0)
  residual : (s 0).code = row.drop m.pc
  unique : (s 0).held.Nodup

theorem advance_exact {s : State 1} (rel : Corresponds row m s)
    (step : machineStep row m = .advance u) :
    ∃ t, next? s 0 = some t ∧ u.pc = m.pc + 1 ∧ Corresponds row u (update s 0 t) := by
  obtain ⟨inside, pc, next⟩ := advanced step
  have code := rel.residual
  rw [List.drop_eq_getElem_cons inside] at code
  rw [rel.same, flag_agreement code rel.unique] at next
  obtain ⟨t, event, tables⟩ := Option.map_eq_some_iff.mp next
  obtain ⟨residual, unique⟩ := consumes_one code rel.unique event
  refine ⟨t, event, pc, .step rel.reached event, ?_, ?_, ?_⟩
  · simpa [update] using tables.symm
  · simpa [update, pc] using residual
  · simpa [update] using unique

theorem path_corresponds (path : MachineReaches row m) :
    ∃ s, Corresponds row m s := by
  induction path with
  | start => exact ⟨initial (program [row]), .start, rfl, rfl, by constructor⟩
  | step _ step ih =>
    obtain ⟨s, rel⟩ := ih
    obtain ⟨t, _, _, after⟩ := advance_exact rel step
    exact ⟨update s 0 t, after⟩

-- A refusal must represent an unfinished, disabled abstract worker.
-- This holds independently of admission and includes a stranded return.
theorem machine_refusal {s : State 1}
    (same : m.tables = flags (s 0)) (code : (s 0).code = row.drop m.pc)
    (unique : (s 0).held.Nodup) (denied : machineStep row m = .blocked) :
    finished (s 0) = false ∧ next? s 0 = none := by
  unfold machineStep at denied
  split at denied
  · rename_i inside
    rw [List.drop_eq_getElem_cons inside] at code
    dsimp only at denied
    split at denied <;> try contradiction
    rw [same, flag_agreement code unique] at denied
    constructor
    · unfold finished
      rw [code]
      rfl
    cases next : next? s 0 <;> simp [next] at denied ⊢
  · split at denied <;> try contradiction
    rename_i atEnd
    rw [atEnd, List.drop_length] at code
    have retained : (s 0).held ≠ [] := by
      intro clear
      simp [same, flags, clear] at denied
    simp [next?, finished, code, retained]

private theorem no_fault (h : admitted ⟨[row], cert⟩) (bound : m.pc ≤ row.length) :
    machineStep row m ≠ .fault := by
  have valid : wellFormed [row] = true := by
    simp only [admitted, check, Bool.and_eq_true] at h
    exact h.1.1
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
  unfold machineStep
  split
  · rename_i inside
    have range := (valid.2 row (by simp)).2 _ (List.getElem_mem inside)
    dsimp only
    rw [ite_eq_left range]
    split <;> simp
  · rw [ite_eq_left (by omega)]
    split <;> simp

theorem machine_safe (h : admitted ⟨[row], cert⟩) :
    ∀ m, MachineReaches row m →
      (∃ s : State 1, Reaches (program [row]) s ∧ m.tables = flags (s 0) ∧
        (s 0).code = row.drop m.pc ∧ ¬ InternalDeadlock s) ∧
      ((∃ u, machineStep row m = .advance u) ∨ machineStep row m = .returned) := by
  intro m path
  have bound := pc_bounded path
  obtain ⟨s, reached, same, code, unique⟩ := path_corresponds path
  have safe := omega_deadlock_free _ h s reached
  refine ⟨⟨s, reached, same, code, safe⟩, ?_⟩
  cases outcome : machineStep row m with
  | advance u => exact .inl ⟨u, rfl⟩
  | returned => exact .inr rfl
  | fault => exact False.elim (no_fault h bound outcome)
  | blocked =>
    obtain ⟨pending, denied⟩ := machine_refusal same code unique outcome
    obtain ⟨i, t, step⟩ := progress safe ⟨0, pending⟩
    have only : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    rw [only, denied] at step
    contradiction

-- No infinite chain of advances is possible, even for unchecked rows.
theorem machine_terminates (row : List Op) (sequence : Nat → MachineState) :
    ¬ ∀ i, machineStep row (sequence i) = .advance (sequence (i + 1)) := by
  intro steps
  have lower (i : Nat) : i ≤ (sequence i).pc := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨_, pc, _⟩ := advanced (steps i)
      rw [pc]
      exact Nat.succ_le_succ ih
  obtain ⟨inside, _⟩ := advanced (steps row.length)
  exact Nat.not_lt_of_ge (lower row.length) inside

theorem runFrom_complete (h : admitted ⟨[row], cert⟩) (path : MachineReaches row m) :
    runFrom row m (row.length - m.pc) = true := by
  have all (fuel : Nat) (u : MachineState) (reached : MachineReaches row u)
      (bound : row.length - u.pc ≤ fuel) : runFrom row u fuel = true := by
    induction fuel generalizing u with
    | zero =>
      rcases (machine_safe h u reached).2 with ⟨v, advance⟩ | done
      · obtain ⟨inside, _⟩ := advanced advance
        omega
      · rw [runFrom, done]
    | succ fuel ih =>
      rcases (machine_safe h u reached).2 with ⟨v, advance⟩ | done
      · obtain ⟨_, pc, _⟩ := advanced advance
        rw [runFrom, advance]
        exact ih v (.step reached advance) (by omega)
      · rw [runFrom, done]
  exact all _ m path (Nat.le_refl _)

theorem runMachine_complete (h : admitted ⟨[row], cert⟩) : runMachine row = true :=
  runFrom_complete h .start

#print axioms advance_exact
#print axioms path_corresponds
#print axioms machine_refusal
#print axioms machine_safe
#print axioms machine_terminates
#print axioms runFrom_complete
#print axioms runMachine_complete

end Omega.Synchronization.Psi
