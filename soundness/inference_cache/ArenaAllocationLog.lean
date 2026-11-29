import ArenaSummary

namespace Omega.Strengthening.Runtime.RecursiveInference.ArenaAllocationLog
open ArenaGrants StoredGraph ArenaSummary

structure Log where
  imported : List (Key × TermRow Key)
  writes : List Insertion

def readRows : List (Key × TermRow Key) → Reader
  | [], _ => none
  | (k,r)::rs, h => if h = k then some r else readRows rs h

-- A live handle identifies its generation. Occupancy checks use the slot
-- alone, since another generation cannot claim a slot that is still live.
private def available (live : List Key) : List Insertion → Bool
  | [] => true
  | w :: ws => decide (w.key.slot ∉ live.map Key.slot) && available (w.key :: live) ws

def Log.valid (l : Log) : Bool :=
  let keys := l.imported.map Prod.fst
  decide (keys.map Key.slot).Nodup && available keys l.writes

private theorem checked_slots (live : List Key) (ws : List Insertion)
    (valid : (live.map Key.slot).Nodup) (fits : available live ws = true) :
    (live.map Key.slot ++ ws.map (fun w => w.key.slot)).Nodup := by
  induction ws generalizing live with
  | nil => simpa using valid
  | cons w ws ih =>
    obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp fits
    have fresh : w.key.slot ∉ live.map Key.slot := of_decide_eq_true free
    have next := ih (w.key :: live) (List.nodup_cons.mpr ⟨fresh,valid⟩) tail
    simp only [List.map_cons,List.cons_append,List.nodup_cons,List.mem_append,not_or] at next
    obtain ⟨_,later⟩ := next.1
    obtain ⟨_,suffix,separate⟩ := List.nodup_append.mp next.2
    apply List.nodup_append.mpr
    refine ⟨valid,List.nodup_cons.mpr ⟨later,suffix⟩,?_⟩
    intro a ha b hb eq
    rcases List.mem_cons.mp hb with rfl | hb
    · apply fresh
      change a = w.key.slot at eq
      rwa [← eq]
    · exact separate a ha b hb eq

theorem Log.distinct_slots {l : Log} (valid : l.valid = true) :
    ((l.imported.map Prod.fst).map Key.slot ++ l.writes.map (fun w => w.key.slot)).Nodup := by
  obtain ⟨initial,steps⟩ := Bool.and_eq_true_iff.mp valid
  exact checked_slots _ _ (of_decide_eq_true initial) steps

def Log.listed (l : Log) (ids : List Key) : Bool :=
  (l.imported.map Prod.fst ++ l.writes.map Insertion.key).all (fun k => decide (k ∈ ids))

def Log.atHeap (l : Log) (limit n : Nat) : Snapshot :=
  (l.writes.take n).foldl (insert limit) (initial (readRows l.imported))

private def Covered (p : Snapshot) (keys : List Key) : Prop :=
  ∀ {h r}, p.read h = some r → h ∈ keys

private theorem initialCovered (rows : List (Key × TermRow Key)) :
    Covered (initial (readRows rows)) (rows.map Prod.fst) := by
  intro h r found
  change readRows rows h = some r at found
  induction rows with
  | nil => cases found
  | cons entry rows ih =>
    obtain ⟨k,row⟩ := entry
    by_cases eq : h = k
    · simp [eq]
    · exact List.mem_cons_of_mem _ (ih (by simpa [readRows,eq] using found))

private theorem insertCovered (old : Covered p keys) :
    Covered (insert limit p w) (w.key :: keys) := by
  intro h r found
  by_cases slot : h.slot = w.key.slot
  · by_cases k : h = w.key
    · simp [k]
    · simp [ArenaSummary.insert,slot,k] at found
  · exact List.mem_cons_of_mem _ (old (by simpa [ArenaSummary.insert,slot] using found))

private theorem vacant {w : Insertion} (old : Covered p keys) (free : w.key.slot ∉ keys.map Key.slot) :
    Vacant p w.key.slot := by
  intro h same
  cases found : p.read h with
  | none => rfl
  | some row => exact False.elim (free (same ▸ List.mem_map_of_mem (f:=Key.slot) (old found)))

private theorem chain_trans (first : Chain limit a b) (last : Chain limit b c) :
    Chain limit a c := by
  induction last with
  | start => exact first
  | push _ free ih => exact .push ih free

private theorem full_chain (ws : List Insertion) (old : Covered p keys)
    (ok : available keys ws = true) :
    Chain limit p (ws.foldl (insert limit) p) := by
  induction ws generalizing p keys with
  | nil => exact .start
  | cons w ws ih =>
    obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact chain_trans (.push .start (vacant old (of_decide_eq_true free)))
      (ih (insertCovered old) tail)

private theorem split_chain (ws : List Insertion) (n : Nat) (old : Covered p keys)
    (ok : available keys ws = true) :
    Chain limit p ((ws.take n).foldl (insert limit) p) ∧
    Chain limit ((ws.take n).foldl (insert limit) p) (ws.foldl (insert limit) p) := by
  induction ws generalizing n p keys with
  | nil => simp; exact .start
  | cons w ws ih =>
    cases n with
    | zero => exact ⟨.start,full_chain _ old ok⟩
    | succ n =>
      obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨before,after⟩ := ih n (insertCovered old) tail
      exact ⟨chain_trans (.push .start (vacant old (of_decide_eq_true free))) before,after⟩

private theorem full_covered (ws : List Insertion) (old : Covered p keys) :
    Covered (ws.foldl (insert limit) p) (keys ++ ws.map Insertion.key) := by
  induction ws generalizing p keys with
  | nil =>
    intro h r found
    simpa using old found
  | cons w ws ih =>
    intro h r hit
    have member := ih (insertCovered (w:=w) old) hit
    simp only [List.map_cons,List.mem_append,List.mem_cons] at member ⊢
    rcases member with ((e | m) | t)
    · exact Or.inr (Or.inl e)
    · exact Or.inl m
    · exact Or.inr (Or.inr t)

-- A query can read only an imported row or a row inserted by this prefix.
theorem Log.read_key {l : Log} {limit n : Nat} {h : Key} {r : TermRow Key}
    (found : (l.atHeap limit n).read h = some r) :
    h ∈ l.imported.map Prod.fst ++ l.writes.map Insertion.key := by
  have earlier := full_covered (l.writes.take n) (initialCovered _) found
  rcases List.mem_append.mp earlier with imported | added
  · exact List.mem_append_left _ imported
  · obtain ⟨w,member,same⟩ := List.mem_map.mp added
    exact List.mem_append_right _ (List.mem_map.mpr ⟨w,List.mem_of_mem_take member,same⟩)

structure Receipt (a : ArenaOperations σ) (limit : Nat) (read : Reader) (ids : List Key) where
  log : Log
  valid : log.valid = true
  listed : log.listed ids = true
  position : σ → Fin (log.writes.length + 1)
  finalRead : (log.atHeap limit log.writes.length).read = read
  rawRead : ∀ h s, a.leaves.read h s = (log.atHeap limit (position s).val).read h
  rawRequired : ∀ h s, a.leaves.required h s = (log.atHeap limit (position s).val).required h

namespace Receipt

variable {a : ArenaOperations σ} {limit : Nat} {read : Reader} {ids : List Key}
    (receipt : Receipt a limit read ids)

theorem chains (n : Nat) :
    Chain limit (initial (readRows receipt.log.imported)) (receipt.log.atHeap limit n) ∧
    Chain limit (receipt.log.atHeap limit n) (receipt.log.atHeap limit receipt.log.writes.length) := by
  simpa [Log.atHeap] using
    split_chain (limit:=limit) receipt.log.writes n (initialCovered _)
      (Bool.and_eq_true_iff.mp receipt.valid).2

def summary : Matches a limit read where
  final := receipt.log.atHeap limit receipt.log.writes.length
  finalRead := receipt.finalRead
  snapshot s := receipt.log.atHeap limit (receipt.position s).val
  initialized s := ⟨_,(receipt.chains (receipt.position s).val).1⟩
  continuing s := (receipt.chains (receipt.position s).val).2
  «matches» := receipt.rawRequired

include receipt in
theorem covered {h r} (found : read h = some r) : h ∈ ids := by
  rw [← receipt.finalRead] at found
  simp only [Log.atHeap,List.take_length] at found
  have member := full_covered receipt.log.writes (initialCovered _) found
  exact of_decide_eq_true ((List.all_eq_true.mp receipt.listed) _ member)

theorem retained {s h r} (found : (receipt.log.atHeap limit (receipt.position s).val).read h = some r) :
    read h = some r := by
  rw [← receipt.finalRead]
  exact ((receipt.chains _).2.keeps found).1

include receipt in
theorem row {s h r} (found : a.leaves.read h s = some r) : read h = some r := by
  apply receipt.retained (s:=s)
  rwa [← receipt.rawRead]

-- The returned key and the row operands must both match the next allocation.
def Allocated (s t : σ) (k : Key) (row : TermRow Key) : Prop :=
  (receipt.position t).val = (receipt.position s).val + 1 ∧
  ∃ w, receipt.log.writes[(receipt.position s).val]? = some w ∧ w.key = k ∧ w.row = row

theorem allocated_at {s t k r} (ok : receipt.Allocated s t k r) :
    a.leaves.read k t = some r := by
  obtain ⟨next,w,atIndex,rfl,rfl⟩ := ok
  obtain ⟨bound,element⟩ := List.getElem?_eq_some_iff.mp atIndex
  rw [receipt.rawRead,next,Log.atHeap,List.take_succ_eq_append_getElem bound,element,List.foldl_append]
  simp [ArenaSummary.insert]

theorem allocated_read {s t k r} (ok : receipt.Allocated s t k r) : read k = some r :=
  receipt.row (receipt.allocated_at ok)

end Receipt

-- The decoded row starts live with no summary. An inserted sort becomes
-- known only at the next prefix. Reading its old generation still fails.
theorem allocation_prefix :
    let imported : Key := ⟨7,2⟩
    let fresh : Key := ⟨3,5⟩
    let l : Log := ⟨[(imported,.variable 0)],[⟨fresh,.sort 0,some false⟩]⟩
    l.valid = true ∧ l.listed [fresh,imported] = true ∧ l.listed [imported] = false ∧
    (l.atHeap 100 0).read imported = some (.variable 0) ∧
    (l.atHeap 100 0).required imported = none ∧ (l.atHeap 100 0).read fresh = none ∧
    (l.atHeap 100 1).required fresh = some 0 ∧ (l.atHeap 100 1).required imported = none ∧
    (l.atHeap 100 1).read ⟨3,4⟩ = none := by
  repeat' constructor

-- Changing the generation cannot free an imported slot or one just allocated.
theorem occupied_slot :
    let w : Insertion := ⟨⟨3,9⟩,.sort 0,some false⟩
    let later : Insertion := ⟨⟨3,10⟩,.sort 1,some false⟩
    (Log.mk [(w.key,w.row)] [later]).valid = false ∧
    (Log.mk [] [w,later]).valid = false ∧
    (Log.mk [(w.key,w.row),(later.key,later.row)] []).valid = false := by
  repeat' constructor

#print axioms Log.distinct_slots
#print axioms Log.read_key
#print axioms Receipt.chains
#print axioms Receipt.summary
#print axioms Receipt.covered
#print axioms Receipt.retained
#print axioms Receipt.row
#print axioms Receipt.allocated_at
#print axioms Receipt.allocated_read
#print axioms allocation_prefix
#print axioms occupied_slot
end Omega.Strengthening.Runtime.RecursiveInference.ArenaAllocationLog
