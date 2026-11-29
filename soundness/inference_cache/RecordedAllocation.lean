import AllocatorRun
import RecordedInsert

namespace Omega.Strengthening.Runtime.RecursiveInference.RecordedAllocation
open ArenaGrants StoredGraph ArenaSummary ArenaAllocationLog

def slots (log : Log) :=
  log.imported.map (fun pair => pair.1.slot) ++ log.writes.map (fun w => w.key.slot)

def flags (log : Log) (s : Fin (log.writes.length+1)) (_ : TermRow Key) :=
  (log.writes[s.val]?).bind Insertion.hasLevelParams

-- Splitting before the observed write puts its slot strictly after every
-- imported or previously allocated slot. Generations do not affect occupancy.
private theorem fresh (log : Log) (distinct : (slots log).Nodup) (i : Fin log.writes.length) :
    log.writes[i].key.slot ∉ log.imported.map (fun p => p.1.slot) ++
      (log.writes.take i.val).map (fun w => w.key.slot) := by
  let slot := fun (w : Insertion) => w.key.slot
  have split : slots log = (log.imported.map (fun p => p.1.slot) ++ (log.writes.take i.val).map slot) ++
      (log.writes[i].key.slot :: (log.writes.drop (i.val+1)).map slot) := by
    have parts := congrArg (List.map slot) (List.take_append_drop i.val log.writes)
    rw [List.map_append,List.drop_eq_getElem_cons i.isLt,List.map_cons] at parts
    simp only [slots,List.append_assoc]
    rw [← parts]
    rfl
  rw [split] at distinct
  intro prior
  exact (List.nodup_append.mp distinct).2.2 _ prior _ (.head _) rfl

private theorem absent_imported (rows : List (Key × TermRow Key))
    (unused : n ∉ rows.map (fun p => p.1.slot)) : Vacant (initial (readRows rows)) n := by
  intro k same
  change readRows rows k = none
  induction rows with
  | nil => rfl
  | cons entry rows ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at unused
    have different : k ≠ entry.1 := fun eq => unused.1 (same ▸ congrArg Key.slot eq)
    simpa [readRows,different] using ih unused.2

private theorem absent_fold (ws : List Insertion) (p : Snapshot) (empty : Vacant p slot)
    (unused : slot ∉ ws.map (fun w => w.key.slot)) :
    Vacant (ws.foldl (ArenaSummary.insert limit) p) slot := by
  induction ws generalizing p with
  | nil => exact empty
  | cons w later ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at unused
    apply ih _ _ unused.2
    intro k same
    have distinct : k.slot ≠ w.key.slot := same ▸ unused.1
    simp [ArenaSummary.insert,distinct,empty k same]

theorem vacant (log : Log) (distinct : (slots log).Nodup) (i : Fin log.writes.length) :
    Vacant (log.atHeap limit i.val) log.writes[i].key.slot := by
  have unused := fresh log distinct i
  simp only [List.mem_append,not_or] at unused
  exact absent_fold _ _ (absent_imported _ unused.1) unused.2

-- Other operations of the supplied arena are arbitrary. These three equations
-- identify the physical readers and allocator for every split in the history.
theorem law (log : Log) (limit : Nat) (a : ArenaOperations (Fin (log.writes.length+1)))
    (distinct : (slots log).Nodup)
    (reads : a.read = fun h i => (log.atHeap limit i.val).read h)
    (required : a.required = fun h i => (log.atHeap limit i.val).required h)
    (allocates : a.insert = RecordedInsert.insert log.writes) :
    AllocatorRun.Law a limit (flags log) := by
  intro r s k t actual
  rw [allocates] at actual
  obtain ⟨i,rfl,rfl,rfl,rfl⟩ := RecordedInsert.exact_call.mp actual
  let w := log.writes[i]
  have fl : flags log i.castSucc w.row = w.hasLevelParams := by simp [flags,w,i.isLt]
  rw [fl]
  change AllocationContract.Returned a limit i.castSucc i.succ w
  let prior := log.atHeap limit i.val
  have vac : Vacant prior w.key.slot := vacant log distinct i
  have next : log.atHeap limit (i.val+1) = ArenaSummary.insert limit prior w := by
    have lt : i.val < log.writes.length := i.isLt
    simp [prior,w,Log.atHeap,List.take_succ_eq_append_getElem lt,-List.take_append_getElem,List.foldl_append]
  apply AllocationContract.returned_iff.mpr
  constructor
  · change ∀ h, h.slot = w.key.slot → a.read h i.castSucc = none
    intro h same
    rw [reads]
    exact vac h same
  · change a.read w.key i.succ = some w.row
    rw [reads]
    change (log.atHeap limit (i.val+1)).read w.key = _
    rw [next]
    simp [ArenaSummary.insert]
  · change a.required w.key i.succ = AllocationExecution.gated (fun h => a.required h i.castSucc) limit w
    rw [required]
    change (log.atHeap limit (i.val+1)).required w.key = AllocationExecution.gated prior.required limit w
    rw [next]
    cases b : CacheScope.rowBound prior.required limit w.row <;> cases f : w.hasLevelParams <;>
      simp [AllocationExecution.gated,Snapshot.required,ScopeHistory.required,ArenaSummary.insert] at b ⊢ <;>
      simp [b,f] <;> rfl
  · intro h ne
    change a.read h i.succ = a.read h i.castSucc
    rw [reads]
    change (log.atHeap limit (i.val+1)).read h = prior.read h
    rw [next]
    by_cases eq : h.slot = w.key.slot
    · simp [ArenaSummary.insert,eq,ne,vac h eq]
    · simp [ArenaSummary.insert,eq]
  · intro h ne
    change a.required h i.succ = a.required h i.castSucc
    rw [required]
    change (log.atHeap limit (i.val+1)).required h = prior.required h
    rw [next]
    by_cases eq : h.slot = w.key.slot
    · simp [Snapshot.required,ScopeHistory.required,ArenaSummary.insert,eq,ne,vac h eq]
    · simp [Snapshot.required,ScopeHistory.required,ArenaSummary.insert,eq]


-- Distinct handles can collide at a live slot. Even an importer that
-- recorded no binding summary for that term still prevents its reuse.
private def collision : Log :=
  ⟨[(⟨7,2⟩,.variable 3)],[⟨⟨7,3⟩,.sort 0,none⟩]⟩

theorem changed_generation_refused (a : ArenaOperations (Fin (collision.writes.length+1)))
    (reads : a.read = fun h i => (collision.atHeap limit i.val).read h)
    (inserts : a.insert = RecordedInsert.insert collision.writes) :
    ((collision.imported.map Prod.fst ++ collision.writes.map Insertion.key).Nodup) ∧
      ¬ AllocatorRun.Law a limit flag := by
  refine ⟨by decide,?_⟩
  intro lawful
  have call := RecordedInsert.returned (ws:=collision.writes) ⟨0,by decide⟩
  rw [← inserts] at call
  have missing := (lawful call).vacant (⟨7,2⟩ : Key) rfl
  rw [reads] at missing
  change some (.variable 3 : TermRow Key) = none at missing
  contradiction

-- Both metadata folds must succeed. One row below has an unknown child
-- bound, another an unknown universe-parameter flag, and a third has both.
theorem unknown_summary :
    let old : Key := ⟨9,4⟩
    let parent : Key := ⟨2,8⟩
    let uncheckedSort : Key := ⟨11,6⟩
    let counted : Key := ⟨5,1⟩
    let log : Log := ⟨[(old,.variable 1)],[⟨parent,.apply old old,some false⟩,
      ⟨uncheckedSort,.sort 0,none⟩,⟨counted,.variable 2,some true⟩]⟩
    let final := log.atHeap 10 3
    (slots log).Nodup ∧ final.read old = some (.variable 1) ∧ final.required old = none ∧
      final.read parent = some (.apply old old) ∧ final.required parent = none ∧
      final.read uncheckedSort = some (.sort 0) ∧ final.required uncheckedSort = none ∧
      final.required counted = some 3 ∧ final.required ⟨5,2⟩ = none := by decide

#print axioms changed_generation_refused
#print axioms unknown_summary

#print axioms vacant
#print axioms law
end Omega.Strengthening.Runtime.RecursiveInference.RecordedAllocation
