import ScopedStore
import RecordedAllocation

namespace Omega.Strengthening.Runtime.ScopedStore
open ArenaGrants RecursiveInference ArenaSummary ArenaAllocationLog Omega.DriverFlow.Handles

-- Cache operations may read at different positions in the same growing arena.
-- A handle belongs to this domain exactly when some prefix can read it.
def Readable (log : Log) (limit : Nat) (h : Key) : Prop :=
  ∃ n row, (log.atHeap limit n).read h = some row

private theorem unique_slot (keys : List Key) (distinct : (keys.map Key.slot).Nodup)
    {a b : Key} (left : a ∈ keys) (right : b ∈ keys) (same : a.slot = b.slot) : a = b := by
  induction keys with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp left with rfl | la <;> rcases List.mem_cons.mp right with rfl | rb
    · rfl
    · exact False.elim (fresh (same ▸ List.mem_map_of_mem rb))
    · exact False.elim (fresh (same ▸ List.mem_map_of_mem la))
    · exact ih rest la rb

theorem readable_unique (log : Log) (limit : Nat) (distinct : (RecordedAllocation.slots log).Nodup)
    {a b : Key} (left : Readable log limit a) (right : Readable log limit b)
    (same : a.slot = b.slot) : a = b := by
  obtain ⟨_,_,lr⟩ := left
  obtain ⟨_,_,rr⟩ := right
  apply unique_slot _ _ (Log.read_key lr) (Log.read_key rr) same
  simpa [RecordedAllocation.slots,List.map_append,List.map_map,Function.comp_def] using distinct

theorem from_empty (log : Log) (limit : Nat) (distinct : (RecordedAllocation.slots log).Nodup)
    (writes : List (Nat × Key × Key)) (subjects : ∀ w ∈ writes, Readable log limit w.2.1) :
    Agrees (Readable log limit)
      (writes.foldl (fun st w => insert st w.1 w.2.1 w.2.2) ⟨[], fun _ => none⟩)
      (writes.foldl (fun t w => put t (w.1,w.2.1) w.2.2) (fun _ => none)) := by
  apply fold_agrees (readable_unique log limit distinct) writes subjects
  intro scope h _
  by_cases base : scope = 0 <;> simp [get,base]

-- The allocator's contract establishes generation uniqueness for the lifetime
-- of this cache. Each cache write supplies only the row that its subject read.
theorem from_allocator {a : ArenaOperations σ} {limit : Nat} {read : Reader} {ids : List Key}
    (history : AllocatorRun.History a limit read ids)
    (writes : List (Nat × Key × Key))
    (subjects : ∀ w ∈ writes, ∃ state row, a.read w.2.1 state = some row) :
    Agrees (fun h => ∃ state row, a.read h state = some row)
      (writes.foldl (fun st w => insert st w.1 w.2.1 w.2.2) ⟨[], fun _ => none⟩)
      (writes.foldl (fun t w => put t (w.1,w.2.1) w.2.2) (fun _ => none)) := by
  let receipt := history.receipt
  have covered (h : Key) (live : ∃ state row, a.read h state = some row) :
      Readable receipt.log limit h := by
    obtain ⟨state,row,found⟩ := live
    exact ⟨(receipt.position state).val,row,(receipt.rawRead h state).symm.trans found⟩
  have distinct : (RecordedAllocation.slots receipt.log).Nodup := by
    simpa [RecordedAllocation.slots,List.map_map,Function.comp_def] using Log.distinct_slots receipt.valid
  intro scope h live
  exact from_empty receipt.log limit distinct writes (fun w mem => covered _ (subjects w mem))
    scope h (covered h live)

#print axioms from_allocator
#print axioms readable_unique
#print axioms from_empty
end Omega.Strengthening.Runtime.ScopedStore
