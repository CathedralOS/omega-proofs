import ArenaOperations
import ScopeHistory

namespace Omega.Strengthening.Runtime.RecursiveInference.ArenaSummary
open ArenaGrants StoredGraph ScopeHistory

-- The live term reader authenticates the complete handle. Summary slots are
-- indexed by its physical slot number and carry a second generation check.
structure Snapshot where
  read : Reader
  slots : Nat → Option ScopeHistory.Slot

def Snapshot.required (p : Snapshot) := ScopeHistory.required p.read p.slots

-- A decoded arena may already contain rows and have no cached summaries.
def initial (rows : Reader) : Snapshot := ⟨rows,fun _ => none⟩

structure Insertion where
  key : Key
  row : TermRow Key
  hasLevelParams : Option Bool

-- Rust writes the summary only if both constructor folds returned a result.
-- The flag's value is immaterial to required_bindings; its presence matters.
def insert (limit : Nat) (p : Snapshot) (w : Insertion) : Snapshot where
  read h := if h.slot = w.key.slot then (if h = w.key then some w.row else none) else p.read h
  slots i := if i = w.key.slot then do
      let d ← CacheScope.rowBound p.required limit w.row
      let _ ← w.hasLevelParams
      return ⟨w.key.generation,d⟩
    else p.slots i

-- A returned slot can be a fresh slot or a vacant one recycled by the arena.
def Vacant (p : Snapshot) (i : Nat) := ∀ h : Key, h.slot = i → p.read h = none

inductive Chain (limit : Nat) (p : Snapshot) : Snapshot → Prop where
  | start : Chain limit p p
  | push : Chain limit p q → Vacant q w.key.slot → Chain limit p (insert limit q w)

variable {p q : Snapshot} {rows : Reader}

private theorem alive (hit : p.required h = some d) : ∃ r, p.read h = some r := by
  cases eq : p.read h with
  | none => simp [Snapshot.required,ScopeHistory.required,eq] at hit
  | some r => exact ⟨r,rfl⟩

private theorem preserved (vac : Vacant p w.key.slot) (hr : p.read h = some r) :
    (insert limit p w).read h = some r ∧ (insert limit p w).required h = p.required h := by
  have other : h.slot ≠ w.key.slot := by
    intro same
    rw [vac h same] at hr
    contradiction
  simp [Snapshot.required,ScopeHistory.required,insert,other,hr]

theorem Chain.keeps (run : Chain limit p q) (hr : p.read h = some r) :
    q.read h = some r ∧ q.required h = p.required h := by
  induction run with
  | start => exact ⟨hr,rfl⟩
  | push run vac ih =>
    obtain ⟨hr',same⟩ := ih
    obtain ⟨row,held⟩ := preserved vac hr'
    exact ⟨row,held.trans same⟩

private theorem copied {p q : Snapshot}
    (kept : ∀ {h d}, p.required h = some d → q.required h = some d)
    (fits : rowFits p.required r d) : rowFits q.required r d := by
  cases r with
  | «variable» | constant | sort => exact fits
  | pi _ _ | lambda _ _ | apply _ _ =>
    obtain ⟨⟨l,hl,lb⟩,⟨r,hr,rb⟩⟩ := fits
    exact ⟨⟨l,kept hl,lb⟩,⟨r,kept hr,rb⟩⟩

private theorem calculated (known : ∀ {h d}, p.required h = some d → d ≤ limit)
    (ok : CacheScope.rowBound p.required limit r = some d) : d ≤ limit ∧ rowFits p.required r d := by
  cases r with
  | «variable» i =>
    simp only [CacheScope.rowBound] at ok
    split at ok
    · cases ok; exact ⟨by omega,rfl⟩
    · contradiction
  | sort | constant => cases ok; exact ⟨Nat.zero_le _,True.intro⟩
  | pi a b | lambda a b | apply a b =>
    cases l : p.required a <;> cases r : p.required b <;>
      rw [CacheScope.rowBound,l,r] at ok <;> try contradiction
    all_goals
      cases ok
      have smallL := known l
      have smallR := known r
      exact ⟨by omega,⟨⟨_,l,by omega⟩,⟨_,r,by omega⟩⟩⟩

private theorem new_bound (ok : (insert limit p w).required w.key = some d) :
    CacheScope.rowBound p.required limit w.row = some d := by
  cases bound : CacheScope.rowBound p.required limit w.row <;> cases flag : w.hasLevelParams <;>
    simp only [Snapshot.required] at bound <;>
    simp [Snapshot.required,ScopeHistory.required,insert,bound,flag] at ok ⊢
  exact Option.some.inj ok

private def Valid (limit : Nat) (p : Snapshot) :=
  ∀ {h r d}, p.read h = some r → p.required h = some d → d ≤ limit ∧ rowFits p.required r d

private theorem inserted (old : Valid limit p) (vac : Vacant p w.key.slot) :
    Valid limit (insert limit p w) := by
  intro h r d hr hit
  have kept {k n} (prior : p.required k = some n) : (insert limit p w).required k = some n := by
    obtain ⟨_,live⟩ := alive prior
    exact (preserved vac live).2.trans prior
  by_cases same : h.slot = w.key.slot
  · by_cases key : h = w.key
    · subst h
      have row : w.row = r := by simpa [insert] using hr
      subst r
      have ⟨bound,fits⟩ := calculated (p:=p) (fun found => by
        obtain ⟨_,live⟩ := alive found
        exact (old live found).1) (new_bound hit)
      exact ⟨bound,copied (@kept) fits⟩
    · simp [insert,same,key] at hr
  · have prior : p.read h = some r := by simpa [insert,same] using hr
    have ⟨bound,fits⟩ := old prior ((preserved vac prior).2.symm.trans hit)
    exact ⟨bound,copied (@kept) fits⟩

private theorem built (run : Chain limit (initial rows) p) : Valid limit p := by
  induction run with
  | start => intro h r d hr hit; simp [Snapshot.required,ScopeHistory.required,initial] at hit
  | push _ vac ih => exact inserted ih vac

-- Each actual heap can precede the final postorder traversal. Successful
-- reads of earlier keys survive all subsequent recorded insertions.
structure Matches (a : ArenaOperations σ) (limit : Nat) (read : Reader) where
  final : Snapshot
  finalRead : final.read = read
  snapshot : σ → Snapshot
  initialized : ∀ s, ∃ rows, Chain limit (initial rows) (snapshot s)
  continuing : ∀ s, Chain limit (snapshot s) final
  «matches» : ∀ h s, a.leaves.required h s = (snapshot s).required h

variable {read : Reader} {ids : List Key} {v : View ids}
    {ds : List (DeclRow (Fin ids.length))} {a : ArenaOperations σ}

-- A returned count in an earlier heap bounds the corresponding term in the
-- final graph, including nonzero counts. No other heap states are involved.
theorem prefix_bound {endHeap : Snapshot} (live : reindex endHeap.read ids = some v)
    (initialized : Chain limit (initial rows) p) (continuing : Chain limit p endHeap)
    (ranked : rank ids h = some i) (hit : p.required h = some d) :
    ∃ n, CacheScope.graphBound (v.graph ds) limit i = some n ∧ n ≤ d := by
  have invariant {k r b} (rr : endHeap.read k = some r) (found : p.required k = some b) :
      b ≤ limit ∧ rowFits p.required r b := by
    obtain ⟨old,thenRead⟩ := alive found
    have preservedRead := (continuing.keeps thenRead).1
    rw [rr] at preservedRead
    cases preservedRead
    exact built initialized thenRead found
  exact stored_bound (ds:=ds) live (@invariant) i ((rank_sound ranked).symm ▸ hit)

theorem Matches.closed (m : Matches a limit read) (live : reindex read ids = some v)
    {s : Nat × σ} (ranked : rank ids h = some i) :
    (a.cache.required h s == some 0) =
      ((a.cache.required h s == some 0) && (CacheScope.graphBound (v.graph ds) limit i == some 0)) := by
  change (a.leaves.required h s.2 == some 0) = ((a.leaves.required h s.2 == some 0) && _)
  rw [m.matches]
  by_cases zero : (m.snapshot s.2).required h = some 0
  · obtain ⟨rows,run⟩ := m.initialized s.2
    have stable : reindex m.final.read ids = some v := m.finalRead.symm ▸ live
    obtain ⟨n,bound,le⟩ := prefix_bound (ds:=ds) stable run (m.continuing s.2) ranked zero
    have eq : n = 0 := by omega
    simp [zero,bound,eq]
  · simp [zero]

-- A single generation check on the term row cannot authenticate stale
-- metadata left at that slot. A missing metadata slot is also unknown.
theorem stale_or_missing :
    let k : Key := ⟨4,3⟩
    let rows : Reader := fun h => if h = k then some (.variable 0) else none
    let stale : Snapshot := ⟨rows,fun _ => some ⟨2,0⟩⟩
    rows k = some (.variable 0) ∧ stale.required k = none ∧ (initial rows).required k = none := by
  repeat' constructor

-- Closing a variable under a lambda decreases the body bound. The same
-- child under application stays open. Unknown flags and checked overflow
-- each suppress the summary, while the inserted term remains live.
theorem insertion_examples :
    let limit := 2^32-1
    let A : Key := ⟨1,1⟩
    let x : Key := ⟨2,1⟩
    let k : Key := ⟨3,2⟩
    let start := initial (fun _ => none)
    let dom := insert limit start ⟨A,.sort 0,some false⟩
    let body := insert limit dom ⟨x,.variable 0,some false⟩
    let lam := insert limit body ⟨k,.lambda A x,some false⟩
    let app := insert limit body ⟨k,.apply A x,some false⟩
    let unknown := insert limit body ⟨k,.lambda A x,none⟩
    let overflow := insert limit body ⟨k,.variable limit,some false⟩
    let missingChild := insert limit dom ⟨k,.lambda A x,some false⟩
    lam.required k = some 0 ∧ app.required k = some 1 ∧ lam.required x = some 1 ∧
      lam.required ⟨3,1⟩ = none ∧ unknown.read k = some (.lambda A x) ∧
      unknown.required k = none ∧ overflow.required k = none ∧ missingChild.required k = none := by
  repeat' constructor

#print axioms stale_or_missing
#print axioms insertion_examples
#print axioms prefix_bound
#print axioms Chain.keeps
#print axioms Matches.closed
end Omega.Strengthening.Runtime.RecursiveInference.ArenaSummary
