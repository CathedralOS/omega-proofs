import AllocationContract

namespace Omega.Strengthening.Runtime.RecursiveInference.AllocatorRun
open ArenaGrants ArenaSummary ArenaAllocationLog AllocationExecution

structure Return (σ : Type) where
  write : Insertion
  after : σ

-- The allocator chooses the handle. The level-parameter fold reads the heap
-- before insertion, just as the binding-count fold does.
def run (a : ArenaOperations σ) (levelParams : σ → TermRow Key → Option Bool) (s : σ) :
    List (TermRow Key) → Option (List (Return σ))
  | [] => some []
  | row::rows => do
    let (k,t) ← a.insert row s
    let rest ← run a levelParams t rows
    return ⟨⟨k,row,levelParams s row⟩,t⟩ :: rest

def stateAt (s : σ) : List (Return σ) → Nat → σ
  | [], _ => s
  | _::_, 0 => s
  | w::ws, n+1 => stateAt w.after ws n

-- Exact records both the chronological raw calls and the handle, row, flag
-- and heap they determine. A failed call has no such execution.
inductive Exact (a : ArenaOperations σ) (levelParams : σ → TermRow Key → Option Bool) :
    σ → List (TermRow Key) → List (Return σ) → Prop where
  | nil : Exact a levelParams s [] []
  | cons : a.insert row s = some (k,t) → Exact a levelParams t rows rest →
      Exact a levelParams s (row::rows) (⟨⟨k,row,levelParams s row⟩,t⟩::rest)

theorem run_iff : run a flag s rows = some records ↔ Exact a flag s rows records := by
  constructor
  · intro ok
    induction rows generalizing s records with
    | nil => cases ok; exact .nil
    | cons row rows ih =>
      obtain ⟨⟨k,t⟩,inserted,tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨later,done,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact .cons inserted (ih done)
  · intro actual
    induction actual with
    | nil => rfl
    | cons call _ ih => simp [run,call,ih]

theorem Exact.call_at (actual : Exact a flag s rows records)
    (found : records[i]? = some w) :
    a.insert w.write.row (stateAt s records i) = some (w.write.key,stateAt s records (i+1)) ∧
    w.write.hasLevelParams = flag (stateAt s records i) w.write.row := by
  induction actual generalizing i with
  | nil => simp at found
  | cons call rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at found
      subst w
      cases rest <;> exact ⟨call,rfl⟩
    | succ j => exact ih (by simpa using found)

theorem Exact.rows {a : ArenaOperations σ} (actual : Exact a flag s requests records) :
    records.map (fun w => w.write.row) = requests := by
  induction actual with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

-- This second execution returns only the final raw heap and also propagates
-- failure. It never reads the recorded flags or returned handle list.
def finish (a : ArenaOperations σ) (s : σ) : List (TermRow Key) → Option σ
  | [] => some s
  | row::rows => do
    let (_,next) ← a.insert row s
    finish a next rows

theorem finish_exact : (run a flag s rows).map (fun rs => stateAt s rs rs.length) = finish a s rows := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    cases call : a.insert row s with
    | none => simp [run,finish,call]
    | some result =>
      obtain ⟨key,t⟩ := result
      simp only [finish,call]
      change _ = finish a t rows
      rw [← ih (s:=t)]
      cases done : run a flag t rows <;> simp [run,call,done,stateAt]

def Law (a : ArenaOperations σ) (limit : Nat) (flag : σ → TermRow Key → Option Bool) : Prop :=
  ∀ {row s k t}, a.insert row s = some (k,t) → AllocationContract.Returned a limit s t ⟨k,row,flag s row⟩

theorem Law.inserted (physical : Law a limit flag) (call : a.insert r s = some (k,t)) :
    a.read k t = some r := (AllocationContract.returned_iff.mp (physical call)).written

structure Inputs (a : ArenaOperations σ) where
  initial : σ
  requests : List (TermRow Key)
  levelParams : σ → TermRow Key → Option Bool
  completed : (run a levelParams initial requests).isSome = true

namespace Inputs
variable {a : ArenaOperations σ} (b : Inputs a)

def returns := (run a b.levelParams b.initial b.requests).get b.completed
def writes := b.returns.map Return.write
def log (imported : List (Key × TermRow Key)) : Log := ⟨imported,b.writes⟩
def state (i : Fin (b.writes.length+1)) := stateAt b.initial b.returns i.val
def final := b.state (Fin.last b.writes.length)

theorem actual : Exact a b.levelParams b.initial b.requests b.returns :=
  run_iff.mp (Option.some_get _).symm

theorem start : b.state 0 = b.initial := by
  change stateAt b.initial b.returns 0 = _
  cases b.returns <;> rfl

theorem finished : finish a b.initial b.requests = some b.final := by
  have eq := finish_exact (a:=a) (flag:=b.levelParams) (s:=b.initial) (rows:=b.requests)
  rw [run_iff.mpr b.actual] at eq
  simpa [final,state,writes] using eq.symm

theorem steps (physical : Law a limit b.levelParams) (i : Fin b.writes.length) :
    AllocationExecution.Step a limit (b.state i.castSucc) (b.state i.succ) b.writes[i] := by
  have inside : i.val < b.returns.length := by simpa [writes] using i.isLt
  let w := b.returns[i.val]
  obtain ⟨call,params⟩ := b.actual.call_at (i:=i.val) (w:=w) (List.getElem?_eq_getElem inside)
  have law := AllocationContract.returned_iff.mp (physical call)
  have entry : b.writes[i] = w.write := by exact List.getElem_map Return.write
  rw [entry]
  rw [← params] at law
  exact law
end Inputs

-- The state projection is needed only because the existing consumer can
-- query an arbitrary σ. Prefix states themselves are produced by run.
structure History (a : ArenaOperations σ) (limit : Nat) (read : Reader) (ids : List Key) where
  inputs : Inputs a
  imported : List (Key × TermRow Key)
  physical : Law a limit inputs.levelParams
  importedDistinct : (imported.map (fun p => p.1.slot)).Nodup
  listed : (inputs.log imported).listed ids = true
  position : σ → Fin (inputs.writes.length + 1)
  stateRead : ∀ h s, a.read h s = a.read h (inputs.state (position s))
  stateRequired : ∀ h s, a.required h s = a.required h (inputs.state (position s))
  initialRead : ∀ h, a.read h inputs.initial = readRows imported h
  initialRequired : ∀ h, a.required h inputs.initial = none
  finalRead : ∀ h, a.read h inputs.final = read h

namespace History
variable {a : ArenaOperations σ} {read : Reader} (history : History a limit read ids)

def execution : Execution a limit read ids where
  log := history.inputs.log history.imported
  importedDistinct := by simpa [Inputs.log,List.map_map,Function.comp_def] using history.importedDistinct
  listed := history.listed
  state := history.inputs.state
  position := history.position
  stateRead := history.stateRead
  stateRequired := history.stateRequired
  initialRead h := by change a.read h (history.inputs.state 0) = _; rw [history.inputs.start]; exact history.initialRead h
  initialRequired h := by change a.required h (history.inputs.state 0) = _; rw [history.inputs.start]; exact history.initialRequired h
  step := history.inputs.steps history.physical
  finalRead := history.finalRead

def receipt := history.execution.receipt

include history in
theorem inserted (call : a.insert r s = some (k,t)) : a.read k t = some r := Law.inserted history.physical call
end History

#print axioms run_iff
#print axioms Exact.call_at
#print axioms Exact.rows
#print axioms finish_exact
#print axioms Inputs.steps
#print axioms History.execution
#print axioms History.receipt
#print axioms History.inserted
end Omega.Strengthening.Runtime.RecursiveInference.AllocatorRun
