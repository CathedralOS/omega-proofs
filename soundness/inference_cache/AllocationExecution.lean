import ArenaAllocationLog

namespace Omega.Strengthening.Runtime.RecursiveInference.AllocationExecution
open ArenaGrants StoredGraph ArenaSummary ArenaAllocationLog

def gated (required : Key → Option Nat) (limit : Nat) (w : Insertion) : Option Nat := do
  let value ← CacheScope.rowBound required limit w.row
  let _ ← w.hasLevelParams
  return value

-- A primitive allocation supplies observable rows and bounds at its two
-- endpoints. It may reuse a vacant slot with a new generation.
structure Step (a : ArenaOperations σ) (limit : Nat) (before after : σ) (w : Insertion) : Prop where
  vacant : ∀ h : Key, h.slot = w.key.slot → a.leaves.read h before = none
  written : a.leaves.read w.key after = some w.row
  measured : a.leaves.required w.key after = gated (fun h => a.leaves.required h before) limit w
  otherRead : ∀ h, h ≠ w.key → a.leaves.read h after = a.leaves.read h before
  otherRequired : ∀ h, h ≠ w.key → a.leaves.required h after = a.leaves.required h before

structure Execution (a : ArenaOperations σ) (limit : Nat) (read : Reader) (ids : List Key) where
  log : Log
  importedDistinct : ((log.imported.map Prod.fst).map Key.slot).Nodup
  listed : log.listed ids = true
  state : Fin (log.writes.length+1) → σ
  position : σ → Fin (log.writes.length+1)
  stateRead : ∀ h s, a.leaves.read h s = a.leaves.read h (state (position s))
  stateRequired : ∀ h s, a.leaves.required h s = a.leaves.required h (state (position s))
  initialRead : ∀ h, a.leaves.read h (state 0) = readRows log.imported h
  initialRequired : ∀ h, a.leaves.required h (state 0) = none
  step : ∀ i : Fin log.writes.length, Step a limit (state i.castSucc) (state i.succ) log.writes[i]
  finalRead : ∀ h, a.leaves.read h (state (Fin.last log.writes.length)) = read h

private theorem inserted_required (p : Snapshot) (w : Insertion) :
    (ArenaSummary.insert limit p w).required w.key = gated p.required limit w := by
  cases bound : CacheScope.rowBound p.required limit w.row <;> cases flag : w.hasLevelParams <;>
    simp [gated,Snapshot.required,ScopeHistory.required,ArenaSummary.insert] at bound ⊢ <;>
    simp [bound,flag] <;> rfl

private theorem step_agrees {a : ArenaOperations σ} (step : Step a limit s t w)
    (rows : ∀ h, a.leaves.read h s = p.read h)
    (bounds : ∀ h, a.leaves.required h s = p.required h) (h : Key) :
    a.leaves.read h t = (ArenaSummary.insert limit p w).read h ∧
    a.leaves.required h t = (ArenaSummary.insert limit p w).required h := by
  by_cases key : h = w.key
  · subst h
    have fields : (fun k => a.leaves.required k s) = p.required := funext bounds
    exact ⟨by simpa [ArenaSummary.insert] using step.written,
      by rw [step.measured,fields,inserted_required]⟩
  · rw [step.otherRead h key,step.otherRequired h key,rows,bounds]
    by_cases slot : h.slot = w.key.slot
    · have empty : p.read h = none := (rows h).symm.trans (step.vacant h slot)
      simp [Snapshot.required,ScopeHistory.required,ArenaSummary.insert,empty,slot,key]
    · simp [Snapshot.required,ScopeHistory.required,ArenaSummary.insert,slot]

private theorem imported_live (rs : List (Key × TermRow Key)) (mem : h ∈ rs.map Prod.fst) :
    ∃ r, readRows rs h = some r := by
  induction rs with
  | nil => simp at mem
  | cons pair rs ih =>
    obtain ⟨k,v⟩ := pair
    by_cases same : h = k
    · exact ⟨v,by simp [readRows,same]⟩
    · obtain ⟨r,old⟩ := ih (by simpa [same] using mem)
      exact ⟨r,by simp [readRows,same,old]⟩

private def keysAt (imported : List (Key × TermRow Key)) (writes : List Insertion) (n : Nat) :=
  imported.map Prod.fst ++ (writes.take n).map Insertion.key

private theorem checked (writes : List Insertion) (imported : List (Key × TermRow Key))
    (distinct : ((imported.map Prod.fst).map Key.slot).Nodup)
    (fresh : ∀ (i : Fin writes.length) (k : Key), k ∈ keysAt imported writes i.val →
      k.slot ≠ writes[i].key.slot) :
    (Log.mk imported writes).valid = true := by
  induction writes generalizing imported with
  | nil => exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true distinct,rfl⟩
  | cons w ws ih =>
    have unused : w.key.slot ∉ (imported.map Prod.fst).map Key.slot := by
      intro taken
      obtain ⟨k,mem,same⟩ := List.mem_map.mp taken
      exact (fresh 0 k (by simpa [keysAt] using mem)) same
    have nextDistinct : ((((w.key,w.row)::imported).map Prod.fst).map Key.slot).Nodup :=
      List.nodup_cons.mpr ⟨unused,distinct⟩
    have tail := ih ((w.key,w.row)::imported) nextDistinct (by
      intro i k mem
      apply fresh i.succ k
      simp [keysAt,List.mem_cons,List.mem_append] at mem ⊢
      grind)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true distinct,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true unused,(Bool.and_eq_true_iff.mp tail).2⟩⟩

namespace Execution

variable {a : ArenaOperations σ} {limit : Nat} {read : Reader} {ids : List Key}
    (run : Execution a limit read ids)

private theorem prefix_state (n : Nat) (hn : n < run.log.writes.length+1) :
    (∀ h, a.leaves.read h (run.state ⟨n,hn⟩) = (run.log.atHeap limit n).read h ∧
      a.leaves.required h (run.state ⟨n,hn⟩) = (run.log.atHeap limit n).required h) ∧
    ∀ k ∈ keysAt run.log.imported run.log.writes n, ∃ r, a.leaves.read k (run.state ⟨n,hn⟩) = some r := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨run.initialRead h,(run.initialRequired h).trans (by
        simp [Log.atHeap,Snapshot.required,ScopeHistory.required,initial])⟩
    · intro k mem
      obtain ⟨r,row⟩ := imported_live _ (by simpa [keysAt] using mem)
      exact ⟨r,(run.initialRead k).trans row⟩
  | succ n ih =>
    let i : Fin run.log.writes.length := ⟨n,by omega⟩
    obtain ⟨agree,live⟩ := ih (by omega)
    have st := run.step i
    have next : run.log.atHeap limit (n+1) =
        ArenaSummary.insert limit (run.log.atHeap limit n) run.log.writes[i] := by
      have lt : n < run.log.writes.length := i.isLt
      simp [Log.atHeap,List.take_succ_eq_append_getElem lt,-List.take_append_getElem,List.foldl_append,i]
    constructor
    · intro h
      rw [next]
      exact step_agrees st (fun k => (agree k).1) (fun k => (agree k).2) h
    · intro k mem
      by_cases same : k = run.log.writes[i].key
      · exact ⟨_,same ▸ st.written⟩
      · have prior : k ∈ keysAt run.log.imported run.log.writes n := by
          have lt : n < run.log.writes.length := i.isLt
          have different : k ≠ run.log.writes[n].key := same
          simpa [keysAt,List.take_succ_eq_append_getElem lt,-List.take_append_getElem,
            List.mem_append,or_assoc,different] using mem
        obtain ⟨r,found⟩ := live k prior
        exact ⟨r,(st.otherRead k same).trans found⟩

theorem agrees (i : Fin (run.log.writes.length+1)) (h : Key) :
    a.leaves.read h (run.state i) = (run.log.atHeap limit i.val).read h ∧
    a.leaves.required h (run.state i) = (run.log.atHeap limit i.val).required h :=
  ((run.prefix_state i.val i.isLt).1 h)

theorem valid : run.log.valid = true := by
  apply checked _ _ run.importedDistinct
  intro i k mem same
  obtain ⟨r,live⟩ := (run.prefix_state i.val i.castSucc.isLt).2 k mem
  have conflict : none = some r := ((run.step i).vacant k same).symm.trans live
  cases conflict

def receipt : Receipt a limit read ids where
  log := run.log
  valid := run.valid
  listed := run.listed
  position := run.position
  finalRead := funext fun h =>
    ((run.agrees (Fin.last run.log.writes.length) h).1.symm.trans (run.finalRead h))
  rawRead h s := (run.stateRead h s).trans (run.agrees (run.position s) h).1
  rawRequired h s := (run.stateRequired h s).trans (run.agrees (run.position s) h).2

end Execution
#print axioms Execution.agrees
#print axioms Execution.valid
#print axioms Execution.receipt
end Omega.Strengthening.Runtime.RecursiveInference.AllocationExecution
