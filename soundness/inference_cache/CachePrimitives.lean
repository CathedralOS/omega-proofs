import RecursiveInference
import HeadHistory

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference Omega.DriverFlow.Handles

-- Comparison can request inference on the shared table. Each new entry
-- records the request and its returned type, in insertion order.
inductive WritesFrom (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (limit : Nat) (scopes : Nat → Option Locals) (initial : Table Key) : Table Key → Prop where
  | same : WritesFrom read v ds limit scopes initial initial
  | store {before : Table Key} : WritesFrom read v ds limit scopes initial before → RecordedRequest v ds limit scopes q →
      RecordedTyping ids read (signature (v.graph ds)) q.context q.term k →
      WritesFrom read v ds limit scopes initial (put before q.key k)

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {limit : Nat} {scopes : Nat → Option Locals}

theorem WritesFrom.history (writes : WritesFrom read v ds limit scopes initial final)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial) :
    PhysicalHistory v ds (signature (v.graph ds)) limit scopes read final := by
  induction writes with
  | same => exact past
  | store _ request typed ih =>
    apply PhysicalHistory.run ih (SharedCache.remember _ _ _ [])
    intro w mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨request,typed⟩

theorem WritesFrom.trans (first : WritesFrom read v ds limit scopes start middle)
    (later : WritesFrom read v ds limit scopes middle finish) : WritesFrom read v ds limit scopes start finish := by
  induction later with
  | same => exact first
  | store _ request typed ih => exact ih.store request typed

-- Arena operations have no inference-table operand in Rust. A comparison
-- may make nested judgments, whose table changes are recorded separately.
structure CacheChanges (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (limit : Nat) (scopes : Nat → Option Locals) (ops : Operations (σ × Table Key))
    (cache : LeafCache.Primitives (Nat × σ)) : Prop where
  covered : ∀ {h r}, read h = some r → h ∈ ids
  row : ∀ {h s r}, cache.read h s = some r → read h = some r
  closed : ∀ {h i s}, rank ids h = some i →
    (cache.required h s == some 0) =
      ((cache.required h s == some 0) && (CacheScope.graphBound (v.graph ds) limit i == some 0))
  heads : ∀ table, HeadMachine.History (fun st => st.2 = table) ops.heads
  allocation : ∀ {r s k after}, allocate ops r s = some (k,after) → after.2 = s.2
  shift : ∀ {h d s k after}, ops.leaves.shift h d s = some (k,after) → after.2 = s.2
  instantiate : ∀ {h s k after}, ops.leaves.instantiate h s = (.ok k,after) → after.2 = s.2
  substitute : ∀ {b a s k after}, ops.replace b a s = some (k,after) → after.2 = s.2
  comparison : ∀ {hs s x d c after}, PhysicalHistory v ds (signature (v.graph ds)) limit scopes read s.2.2 →
    ops.compare hs s x d c = some (true,after) →
    WritesFrom read v ds limit scopes s.2.2 after.2.2

structure CacheEffects (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (limit : Nat) (scopes : Nat → Option Locals) (ops : Operations (σ × Table Key))
    (cache : LeafCache.Primitives (Nat × σ)) : Prop extends CacheChanges read v ds limit scopes ops cache where
  opened : ∀ {hs ctx h i s}, rank ids h = some i → readBindings (v.graph ds) hs = some ctx →
    (cache.required h s == some 0) = false →
    scopes (cache.scope (hs.map (fun i => ids[i.val])) s).1 = some ctx

variable {ops : Operations (σ × Table Key)} {cache : LeafCache.Primitives (Nat × σ)}

theorem CacheChanges.request {hs : List (Fin ids.length)} (f : CacheChanges read v ds limit scopes ops cache)
    (ranked : rank ids h = some i) (opened : (cache.required h s == some 0) = false →
      scopes (cache.scope (hs.map (fun i : Fin ids.length => ids[i.val])) s).1 = some ctx) :
    RecordedRequest v ds limit scopes (LeafCache.request cache (hs.map (fun i => ids[i.val])) ctx h s) := by
  refine ⟨i,ranked,f.closed ranked,?_⟩
  intro flag
  change (cache.required h s == some 0) = false at flag
  have openScope := opened flag
  change scopes (LeafCache.selectedScope cache _ h s).1 = some ctx
  cases req : cache.required h s with
  | none => simpa [LeafCache.selectedScope,req] using openScope
  | some n => cases n with
    | zero => simp [req] at flag
    | succ n => simpa [LeafCache.selectedScope,req] using openScope

theorem CacheEffects.request (f : CacheEffects read v ds limit scopes ops cache)
    (ranked : rank ids h = some i) (bound : readBindings (v.graph ds) hs = some ctx) :
    RecordedRequest v ds limit scopes (LeafCache.request cache (hs.map (fun i => ids[i.val])) ctx h s) :=
  f.toCacheChanges.request ranked (f.opened ranked bound)

theorem read_mem (covered : ∀ {h r}, read h = some r → h ∈ ids)
    (known : Reads read h tree) : h ∈ ids := by
  cases known <;> apply covered <;> assumption

private theorem replay_domain {m : Table Key} {pair : Nat × Key} {hist : List (Write Locals Key)}
    (start : ∀ k, m pair = some k → ∃ i, rank ids pair.2 = some i)
    (writes : ∀ w ∈ hist, ∃ i, rank ids w.request.term = some i)
    (found : Omega.DriverFlow.Handles.replay m pair hist = some k) : ∃ i, rank ids pair.2 = some i := by
  induction hist with
  | nil => exact start k found
  | cons w ws ih =>
    by_cases hit : w.request.key = pair
    · rw [← hit]
      exact writes w (by simp)
    · exact ih (fun u mem => writes u (List.mem_cons_of_mem w mem))
        (by simpa [Omega.DriverFlow.Handles.replay,hit] using found)

theorem history_rank (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read table)
    (found : table (scopeID,h) = some k) : ∃ i, rank ids h = some i := by
  induction past generalizing k with
  | empty => contradiction
  | run _ ran writes ih =>
    apply replay_domain (pair:=(scopeID,h)) (fun k => @ih k) _ ((Compiled.all_entries ran _).symm.trans found)
    intro w mem
    obtain ⟨i,ranked,_⟩ := (writes w mem).1
    exact ⟨i,ranked⟩

#print axioms WritesFrom.history
#print axioms CacheEffects.request
#print axioms history_rank
end Omega.Strengthening.Runtime.RecursiveInference
