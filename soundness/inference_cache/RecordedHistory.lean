import RecordedAllocation
import PhysicalCheckWindow

namespace Omega.Strengthening.Runtime.RecursiveInference.RecordedHistory
open ArenaGrants StoredGraph ArenaSummary ArenaAllocationLog AllocatorRun
open PhysicalCheckReturn

abbrev Cursor (log : Log) := Fin (log.writes.length + 1)

-- Each raw cursor names the prefix ending immediately before that insertion.
-- The projected window adds one reserved failure position, which reads cursor zero.
def window (log : Log) : Window (Cursor log) := ⟨log.writes.length,id,inferInstance⟩

structure Capture (log : Log) (limit : Nat) where
  raw : CheckTranscript.Operations (Cursor log)
  requests : List (TermRow Key)
  flag : Cursor log → TermRow Key → Option Bool
  distinct : (RecordedAllocation.slots log).Nodup
  rows : requests = log.writes.map Insertion.row
  flags : ∀ i : Fin log.writes.length, flag i.castSucc log.writes[i].row = log.writes[i].hasLevelParams
  reads : raw.arena.read = fun h s => (log.atHeap limit s.val).read h
  required : raw.arena.required = fun h s => (log.atHeap limit s.val).required h
  allocates : raw.arena.insert = RecordedInsert.insert log.writes

private theorem exact_steps {a : ArenaOperations σ} {flag : σ → TermRow Key → Option Bool}
    (state : Fin (n+1) → σ) (write : Fin n → Insertion)
    (calls : ∀ i, a.insert (write i).row (state i.castSucc) = some ((write i).key,state i.succ))
    (flags : ∀ i, flag (state i.castSucc) (write i).row = (write i).hasLevelParams) :
    AllocatorRun.Exact a flag (state 0) (List.ofFn (fun i => (write i).row))
      (List.ofFn (fun i => ⟨write i,state i.succ⟩)) := by
  induction n with
  | zero => simp [List.ofFn_zero,AllocatorRun.Exact.nil]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    have first := calls 0
    have rest := ih (fun i => state i.succ) (fun i => write i.succ)
      (fun i => calls i.succ) (fun i => flags i.succ)
    have actual := AllocatorRun.Exact.cons first rest
    have same := flags 0
    cases w : write 0 with
    | mk k r f =>
      rw [w] at same
      have zero : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
      rw [zero] at same
      simpa only [w,zero,same] using actual

private theorem indexed_state (state : Fin (n+1) → σ) (write : Fin n → Insertion)
    (i : Fin (n+1)) :
    stateAt (state 0) (List.ofFn (fun j => ⟨write j,state j.succ⟩)) i.val = state i := by
  induction n with
  | zero => obtain rfl : i = 0 := Fin.ext (by omega); rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun i => state i.succ) (fun i => write i.succ) j

namespace Capture
variable {log : Log} {limit : Nat} (c : Capture log limit)

def operations := ((window log).operations c.raw).arena
def levelParams (s : (window log).Index) := c.flag ((window log).heap s)

theorem raw_law : AllocatorRun.Law c.raw.arena limit c.flag := by
  intro r s k t call
  have step := RecordedAllocation.law log limit c.raw.arena c.distinct c.reads c.required c.allocates call
  have raw := call
  rw [c.allocates] at raw
  obtain ⟨i,rfl,rfl,rfl,rfl⟩ := RecordedInsert.exact_call.mp raw
  rw [c.flags i]
  simpa [RecordedAllocation.flags,i.isLt] using step

private theorem located (i : Cursor log) : (window log).locate i = some i := by
  obtain ⟨j,found⟩ := PhysicalCheckReturn.Window.locate_complete (f:=window log) i
  have same : j = i := PhysicalCheckReturn.Window.locate_sound found
  exact same ▸ found

private theorem inserted (i : Fin log.writes.length) :
    c.operations.insert log.writes[i].row i.castSucc.succ = some (log.writes[i].key,i.succ.succ) := by
  change (window log).restrict (c.raw.arena.insert _) i.castSucc.succ = _
  rw [c.allocates]
  unfold PhysicalCheckReturn.Window.restrict
  change (RecordedInsert.insert log.writes log.writes[i].row i.castSucc).bind _ = _
  rw [RecordedInsert.returned i]
  change ((window log).locate i.succ).bind _ = _
  rw [located]
  rfl

private def records (log : Log) : List (AllocatorRun.Return (window log).Index) :=
  List.ofFn fun i : Fin log.writes.length => ⟨log.writes[i],i.succ.succ⟩

private theorem runs : AllocatorRun.run c.operations c.levelParams (0 : Cursor log).succ c.requests =
    some (records log) := by
  have exact := exact_steps (a:=c.operations) (flag:=c.levelParams) (fun i : Cursor log => i.succ)
    (fun i => log.writes[i]) c.inserted c.flags
  apply AllocatorRun.run_iff.mpr
  rw [c.rows]
  have rows : List.ofFn (fun i : Fin log.writes.length => log.writes[i].row) = log.writes.map Insertion.row := by
    change List.ofFn (Insertion.row ∘ fun i : Fin log.writes.length => log.writes[i]) = _
    rw [← List.map_ofFn]
    exact congrArg (List.map Insertion.row) (List.ofFn_getElem (xs:=log.writes))
  rw [← rows]
  exact exact

def inputs : AllocatorRun.Inputs c.operations where
  initial := (0 : Cursor log).succ
  requests := c.requests
  levelParams := c.levelParams
  completed := by rw [c.runs]; rfl


private theorem returned : c.inputs.returns = records log :=
  Option.some.inj ((Option.some_get c.inputs.completed).trans c.runs)

theorem writes : c.inputs.writes = log.writes := by
  unfold Inputs.writes
  rw [c.returned]
  unfold records
  rw [List.map_ofFn]
  exact List.ofFn_getElem (xs:=log.writes)

private def index (i : Fin (c.inputs.writes.length+1)) : Cursor log :=
  ⟨i.val,by rw [←c.writes]; exact i.isLt⟩

theorem state_at (i : Fin (c.inputs.writes.length+1)) :
    c.inputs.state i = (c.index i).succ := by
  unfold Inputs.state
  rw [c.returned]
  exact indexed_state (fun i : Cursor log => i.succ) (fun i => log.writes[i]) (c.index i)

theorem final_state : c.inputs.final = (Fin.last log.writes.length).succ := by
  unfold Inputs.final
  rw [c.state_at]
  have endIdx : c.index (Fin.last c.inputs.writes.length) = Fin.last log.writes.length :=
    Fin.ext (congrArg List.length c.writes)
  rw [endIdx]

private def position (s : (window log).Index) : Fin (c.inputs.writes.length+1) :=
  ⟨((window log).heap s).val,by rw [c.writes]; exact Fin.isLt _⟩

private def reader_history {ids : List Key} (listed : log.listed ids = true) :
    AllocatorRun.History c.operations limit (log.atHeap limit log.writes.length).read ids where
  inputs := c.inputs
  imported := log.imported
  physical := (window log).allocator_law c.raw c.raw_law
  importedDistinct := (List.nodup_append.mp c.distinct).1
  listed := by simpa only [Inputs.log,c.writes] using listed
  position := c.position
  stateRead h s := by
    rw [c.state_at]
    rfl
  stateRequired h s := by
    rw [c.state_at]
    rfl
  initialRead h := congrFun (congrFun c.reads h) 0
  initialRequired h := (congrFun (congrFun c.required h) 0).trans (by
    simp [Log.atHeap,ArenaSummary.initial,Snapshot.required,ScopeHistory.required])
  finalRead h := by
    rw [c.final_state]
    exact congrFun (congrFun c.reads h) _

def dumpRead (cells : List Cell) (key : Cell → Key) (row : Cell → TermRow Key) : Reader :=
  fun h => (cells.find? fun c => key c == h).map row

-- Compare every key in the independent final dump, and require every
-- imported or written key to appear there. These finite checks determine
-- both readers on the entire key space, including stale generations.
def matchesDump (log : Log) (limit : Nat) (cells : List Cell) (key : Cell → Key) (row : Cell → TermRow Key) : Bool :=
  let ids := cells.map key
  (log.listed ids && decide ids.Nodup) && ids.all fun h => decide ((log.atHeap limit log.writes.length).read h = dumpRead cells key row h)

include c in
theorem final_read (cells : List Cell) (key : Cell → Key) (row : Cell → TermRow Key)
    (checked : matchesDump log limit cells key row = true) :
    (log.atHeap limit log.writes.length).read = dumpRead cells key row := by
  obtain ⟨roster,onDump⟩ := Bool.and_eq_true_iff.mp checked
  have listed := (Bool.and_eq_true_iff.mp roster).1
  funext h
  by_cases live : h ∈ cells.map key
  · exact of_decide_eq_true (List.all_eq_true.mp onDump h live)
  · cases left : (log.atHeap limit log.writes.length).read h with
    | some r => exact False.elim (live ((c.reader_history listed).receipt.covered left))
    | none =>
      unfold dumpRead
      cases found : cells.find? (fun c => key c == h) with
      | none => rfl
      | some cell =>
        have same : key cell = h := by simpa using List.find?_some found
        exact False.elim (live (same ▸ List.mem_map_of_mem (f:=key) (List.mem_of_find?_eq_some found)))

def history (cells : List Cell) (key : Cell → Key) (row : Cell → TermRow Key)
    (checked : matchesDump log limit cells key row = true) :
    AllocatorRun.History c.operations limit (dumpRead cells key row) (cells.map key) :=
  c.final_read cells key row checked ▸ c.reader_history (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1

end Capture

namespace Example
private def a : Key := ⟨8,1⟩
private def b : Key := ⟨9,3⟩
private def stale : Key := ⟨9,2⟩
private def log : Log := ⟨[(a,.sort 0)],[⟨b,.sort 1,none⟩]⟩
private def cells : List (Key × TermRow Key) := [(b,.sort 1),(a,.sort 0)]

theorem generation_and_coverage :
    Capture.matchesDump log 7 cells Prod.fst Prod.snd = true ∧
    Capture.matchesDump log 7 [(stale,.sort 1),(a,.sort 0)] Prod.fst Prod.snd = false ∧
    Capture.matchesDump log 7 [(a,.sort 0)] Prod.fst Prod.snd = false ∧
    Capture.matchesDump log 7 [(b,.sort 2),(a,.sort 0)] Prod.fst Prod.snd = false ∧
    Capture.matchesDump log 7 (cells ++ [(b,.sort 2)]) Prod.fst Prod.snd = false := by decide
end Example

#print axioms Capture.raw_law
#print axioms Capture.writes
#print axioms Capture.state_at
#print axioms Capture.final_state
#print axioms Capture.final_read
#print axioms Capture.history
#print axioms Example.generation_and_coverage

end Omega.Strengthening.Runtime.RecursiveInference.RecordedHistory
