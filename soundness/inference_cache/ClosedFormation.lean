import ReturnSequence
import DecodedCache
import ArenaAllocationLog

namespace Omega.Strengthening.Runtime.ClosedFormation
open ArenaGrants StoredGraph CacheScope CacheScope.Session ReturnSequence

-- A backward reference strictly decreases the ordinal. Using the table
-- length as fuel lets Lean evaluate this check on concrete return records.
private def bound (g : Graph) : Nat → Fin g.size → Option Nat
  | 0, _ => none
  | fuel+1, h => rowBound (fun j => bound g fuel (widen h j)) 4294967295 (g.sourceRow h)

private theorem bound_exact (g : Graph) (fuel : Nat) (h : Fin g.size) (enough : h.val < fuel) :
    bound g fuel h = graphBound g 4294967295 h := by
  induction fuel generalizing h with
  | zero => omega
  | succ f ih =>
    rw [bound,graphBound]
    congr 1
    funext j
    exact ih (widen h j) (Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ enough))

-- Look up both generation-bearing handles in the same postorder snapshot.
-- Only the subject needs a zero bound. Its synthesized result can have
-- been allocated later and acquires closure from the typing derivation.
def check (rows : Rows) (h k : Key) : Bool :=
  let ids := rows.map Prod.fst
  match reindex (reader rows) ids, rank ids h, rank ids k with
  | some v, some i, some _ => bound (v.graph []) ids.length i == some 0
  | _, _, _ => false

-- The slot retains the generation recorded with its count. A missing count
-- stays unknown; the reader separately authenticates the live term handle.
def slotsOf (counts : List (Key × Option Nat)) (slot : Nat) : Option ScopeHistory.Slot := do
  let (key,count) ← counts.find? (fun entry => entry.1.slot == slot)
  return ⟨key.generation,← count⟩

private def within (summary : Key → Option Nat) (h : Key) (room : Nat) : Bool :=
  (summary h).any (· ≤ room)

private def fits (summary : Key → Option Nat) (r : TermRow Key) (d : Nat) : Bool :=
  match r with
  | .variable i => i+1 == d
  | .sort _ | .constant _ => true
  | .pi a b | .lambda a b => within summary a d && within summary b (d+1)
  | .apply a b => within summary a d && within summary b d

private theorem within_sound (ok : within summary h room = true) :
    ∃ n, summary h = some n ∧ n ≤ room := by
  cases e : summary h <;> simp_all [within]

private theorem fits_sound {r : TermRow Key} (ok : fits summary r d = true) :
    ScopeHistory.rowFits summary r d := by
  cases r with
  | «variable» i => exact beq_iff_eq.mp ok
  | sort | constant => trivial
  | pi _ _ | lambda _ _ | apply _ _ =>
    exact ⟨within_sound (Bool.and_eq_true_iff.mp ok).1,within_sound (Bool.and_eq_true_iff.mp ok).2⟩

private theorem lookup_entry {xs : Rows} (hit : xs.lookup h = some r) : (h,r) ∈ xs := by
  induction xs with
  | nil => cases hit
  | cons entry xs ih =>
    obtain ⟨k,v⟩ := entry
    by_cases eq : k = h
    · subst k
      have same : v = r := by simpa [List.lookup] using hit
      exact same ▸ List.Mem.head _
    · exact .tail _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using hit))

-- Missing metadata is permitted. A parent that claims a count must have
-- authenticated counts for both children, including an open binder body.
def soundSlots (rows : Rows) (slots : Nat → Option ScopeHistory.Slot) : Bool :=
  let summary := ScopeHistory.required (reader rows) slots
  rows.all fun (key,row) =>
    match summary key with
    | none => true
    | some d => d ≤ 4294967295 && fits summary row d

def observed (rows : Rows) (slots : Nat → Option ScopeHistory.Slot) (h k : Key) : Bool :=
  let ids := rows.map Prod.fst
  (reindex (reader rows) ids).isSome && (rank ids h).isSome && (rank ids k).isSome &&
    soundSlots rows slots && ScopeHistory.required (reader rows) slots h == some 0

private theorem check_bound {rows : Rows} {v : View (rows.map Prod.fst)} {i j : Fin (rows.map Prod.fst).length}
    (live : reindex (reader rows) _ = some v) (hi : rank (rows.map Prod.fst) h = some i) (ki : rank (rows.map Prod.fst) k = some j)
    (zero : graphBound (v.graph []) 4294967295 i = some 0) : check rows h k = true := by
  simp only [check,live,hi,ki,beq_iff_eq]
  exact (bound_exact (v.graph []) _ i i.isLt).trans zero

theorem check_of_stored {rows : Rows} (ok : observed rows slots h k = true) : check rows h k = true := by
  simp only [observed,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨reindexed,input⟩,result⟩,sound⟩,zero⟩ := ok
  obtain ⟨v,live⟩ := Option.isSome_iff_exists.mp reindexed
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp input
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp result
  have valid {a row d} (rr : reader rows a = some row) (found : ScopeHistory.required (reader rows) slots a = some d) :
      d ≤ 4294967295 ∧ ScopeHistory.rowFits (ScopeHistory.required (reader rows) slots) row d := by
    have entry := List.all_eq_true.mp sound _ (lookup_entry rr)
    simp only [found,Bool.and_eq_true,decide_eq_true_eq] at entry
    exact ⟨entry.1,fits_sound entry.2⟩
  obtain ⟨n,actual,small⟩ := ScopeHistory.stored_bound (ds:=[]) live (@valid) i ((rank_sound hi).symm ▸ zero)
  exact check_bound live hi hj ((Nat.eq_zero_of_le_zero small) ▸ actual)

-- When the allocator history has already been verified, its invariant covers
-- the local slot checks and preserves earlier reads through intervening writes.
theorem check_of_receipt {rows : Rows} {v : View (rows.map Prod.fst)} {i j : Fin (rows.map Prod.fst).length}
    {a : RecursiveInference.ArenaOperations σ}
    (receipt : RecursiveInference.ArenaAllocationLog.Receipt a 4294967295 (reader rows) (rows.map Prod.fst))
    (live : reindex (reader rows) _ = some v) (hi : rank (rows.map Prod.fst) h = some i) (ki : rank (rows.map Prod.fst) k = some j)
    (zero : a.required h s = some 0) : check rows h k = true := by
  have flag := receipt.summary.closed (ds:=[]) (s:=(0,s)) live hi
  change (a.required h s == some 0) = ((a.required h s == some 0) && _) at flag
  apply check_bound live hi ki
  simpa [zero] using flag.symm

theorem transported {rows : Rows} {ctx : Locals} (closed : check rows h k = true)
    (typed : PhysicalTyping (reader rows) sig ctx h k) (dest : Locals) :
    ∃ t T : Tm 0, Reads (reader rows) h (erase t) ∧ Reads (reader rows) k (erase T) ∧
      Synth sig .empty t T ∧ Reads (reader rows) h (erase (weaken t : Tm dest.depth)) ∧
      Reads (reader rows) k (erase (weaken T : Tm dest.depth)) ∧
      Synth sig dest.ctx (weaken t) (weaken T) := by
  unfold check at closed
  dsimp only at closed
  split at closed <;> try contradiction
  rename_i v i j live input result
  have rh := rank_sound input
  have rk := rank_sound result
  rw [← rh,← rk] at typed ⊢
  obtain ⟨a,A,ra,rA,der⟩ := typed
  obtain ⟨t,T,rt,rT,empty,rt',rT',moved⟩ := decoded_cache_reuse (v.graph []) i j ctx.ctx dest.ctx
    ((bound_exact (v.graph []) _ i i.isLt).symm.trans (beq_iff_eq.mp closed))
    ((physical_readback live [] i a).mp ra) ((physical_readback live [] j A).mp rA) der
  exact ⟨t,T,(physical_readback live [] i _).mpr rt,(physical_readback live [] j _).mpr rT,empty,
    (physical_readback live [] i _).mpr rt',(physical_readback live [] j _).mpr rT',moved⟩

theorem closed_synthesis {rows : Rows} (closed : check rows h k = true)
    (typed : PhysicalTyping (reader rows) sig ctx h k) :
    ∃ t T : Tm 0, Reads (reader rows) h (erase t) ∧ Reads (reader rows) k (erase T) ∧
      Synth sig .empty t T := by
  obtain ⟨t,T,rt,rT,der,_⟩ := transported closed typed ctx
  exact ⟨t,T,rt,rT,der⟩

theorem uniform {rows : Rows} (closed : check rows h k = true)
    (typed : PhysicalTyping (reader rows) sig ctx h k) : Uniform (reader rows) sig h k := by
  intro dest
  obtain ⟨_,_,_,_,_,source,result,der⟩ := transported closed typed dest
  exact ⟨_,_,source,result,der⟩

theorem stored_formation {rows : Rows} (ok : observed rows slots h k = true)
    (typed : PhysicalTyping (reader rows) sig ctx h k) :
    (∃ t T : Tm 0, Reads (reader rows) h (erase t) ∧ Reads (reader rows) k (erase T) ∧
      Synth sig .empty t T) ∧ Uniform (reader rows) sig h k :=
  ⟨closed_synthesis (check_of_stored ok) typed,uniform (check_of_stored ok) typed⟩

namespace Example
private def key (slot : Nat) : Key := ⟨slot,1⟩
private def terms (index : Nat) : Rows :=
  [(key 0,.sort 0),(key 1,.variable index),(key 2,.pi (key 0) (key 1)),(key 3,.sort 1)]
private def writer : Locals := ⟨1,.ext .empty (.univ 0)⟩

-- Both codomains synthesize at the same universe in the writer's context.
-- Index zero denotes the Pi's own binder. Index one needs the writer's binder.
private theorem formed (sig : Sig) (i : Fin 2) :
    PhysicalTyping (reader (terms i.val)) sig writer (key 2) (key 3) := by
  refine ⟨.pi (.univ 0) (.var i),.univ 1,.pi rfl (.univ rfl) (.var rfl),.univ rfl,?_⟩
  apply Synth.pi (i:=1) (j:=0) .sort .refl (.var i)
  exact Fin.cases .refl (fun j => Fin.cases .refl (fun k => k.elim0) j) i

theorem dependent_binder (sig : Sig) :
    Uniform (reader (terms 0)) sig (key 2) (key 3) ∧
    PhysicalTyping (reader (terms 1)) sig writer (key 2) (key 3) ∧
    check (terms 1) (key 2) (key 3) = false ∧
    check (terms 0) (key 2) ⟨3,2⟩ = false := by
  exact ⟨uniform (by decide) (formed sig 0),formed sig 1,by decide,by decide⟩

private def counts (child : Key) (amount : Option Nat) :=
  slotsOf [(key 0,some 0),(child,amount),(key 2,some 0)]

-- The result universe has no summary in any of these tables. It needs only
-- a live row. Missing, stale or understated metadata on the Pi's child fails.
theorem observed_counts :
    observed (terms 0) (counts (key 1) (some 1)) (key 2) (key 3) = true ∧
    observed (terms 0) (counts (key 1) none) (key 2) (key 3) = false ∧
    observed (terms 0) (counts ⟨1,2⟩ (some 1)) (key 2) (key 3) = false ∧
    observed (terms 0) (counts (key 1) (some 0)) (key 2) (key 3) = false ∧
    observed (terms 1) (counts (key 1) (some 2)) (key 2) (key 3) = false := by decide
end Example

#print axioms transported
#print axioms closed_synthesis
#print axioms uniform
#print axioms Example.dependent_binder
#print axioms check_of_stored
#print axioms check_of_receipt
#print axioms stored_formation
#print axioms Example.observed_counts
end Omega.Strengthening.Runtime.ClosedFormation
