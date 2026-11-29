import CachePrimitives
import ApplicationHistory
import BinderHistory

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference Omega.DriverFlow.Handles

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {limit : Nat} {scopes : Nat → Option Locals}
  {ops : Operations (σ × Table Key)} {cache : LeafCache.Primitives (Nat × σ)}

private theorem compute_table (f : CacheEffects read v ds limit scopes ops cache)
    (ok : LeafCache.compute ops.leaves pre hs r s = some (.ok k,last)) : last.2 = s.2 := by
  cases r with
  | «variable» i =>
    by_cases valid : i < 2^32-1 ∧ i < hs.length
    · simp only [LeafCache.compute,ite_eq_left valid] at ok
      obtain ⟨stored,_,body⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨_,after⟩,shift,ret⟩ := Option.bind_eq_some_iff.mp body
      cases ret; exact f.shift shift
    · simp [LeafCache.compute,valid] at ok
  | sort l =>
    by_cases valid : l < 2^32-1
    · simp only [LeafCache.compute,ite_eq_left valid] at ok
      obtain ⟨⟨_,after⟩,ins,ret⟩ := Option.bind_eq_some_iff.mp ok
      cases ret; exact f.allocation (r:=.sort (l+1)) ins
    · simp [LeafCache.compute,valid] at ok
  | constant i =>
    cases found : pre[i]? with
    | none => simp [LeafCache.compute,found] at ok
    | some entry =>
      by_cases mono : entry.levelArity = 0
      · cases effect : ops.leaves.instantiate entry.type s with | mk answer after =>
          cases answer with
          | error => simp [LeafCache.compute,found,mono,effect] at ok
          | ok result =>
            obtain ⟨rfl,rfl⟩ : result = k ∧ after = last := by simpa [LeafCache.compute,found,mono,effect] using ok
            exact f.instantiate effect
      · simp [LeafCache.compute,found,mono] at ok
  | _ => simp [LeafCache.compute] at ok

private theorem leaf_table (f : CacheEffects read v ds limit scopes ops cache)
    (done : leaf ops pre ids hs h st = some (k,last)) : last.2.2 = st.2.2 := by
  obtain ⟨r,_,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨answer,after⟩,computed,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases answer with
  | error => contradiction
  | ok result => cases ret; exact compute_table f computed

private theorem dispatch_history (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (effects : Effects read v pre ds ops) (f : CacheEffects read v ds limit scopes ops cache)
    (P : Table Key → Prop)
    (append : ∀ {a b}, P a → WritesFrom read v ds limit scopes a b → P b)
    (children : ∀ {xs h st k last ctx}, readBindings (v.graph ds) xs = some ctx →
      P st.2.2 → child xs h st = some (k,last) →
      Observation read v pre ds xs h k ∧ P last.2.2)
    (bound : readBindings (v.graph ds) hs = some ctx) (past : P st.2.2)
    (ran : dispatch read ids pre ops child hs h row st = some (k,last)) :
    (∃ i, rank ids h = some i) ∧ Observation read v pre ds hs h k ∧ P last.2.2 := by
  obtain ⟨i,ranked,step⟩ := Option.bind_eq_some_iff.mp ran
  refine ⟨⟨i,ranked⟩,?_⟩
  have hmem : h ∈ ids := rank_sound ranked ▸ List.getElem_mem i.isLt
  let G := fun s : σ × Table Key => P s.2
  have heads {x budget s hd left z} (valid : G s)
      (ok : HeadMachine.normalizeFinite ids read pre ops.heads x budget s = some (hd,left,z)) : G z := by
    have same := HeadMachine.normalizeFinite_preserves (f.heads s.2) rfl ok
    change P z.2
    rw [same]; exact valid
  have alloc {r s k after} (valid : G s) (ok : allocate ops r s = some (k,after)) : G after := by
    change P after.2
    rw [f.allocation ok]; exact valid
  have same {x y : σ × Table Key} (ok : y.2 = x.2) (p : G x) : G y := by
    change P y.2; rw [ok]; exact p
  cases row with
  | pi | lambda => exact binder_history (G:=G) live packed effects children (@heads) (@alloc) bound past step
  | apply =>
    apply application_history G effects bound past children (@heads) _ _ _ step
    · intro l s k next valid ok; exact alloc (r:=.sort l) valid ok
    · intro bs s x d c next valid ok; exact append valid (f.comparison ok)
    · intro B a s k next valid ok; exact same (f.substitute ok) valid
  | «variable» | constant | sort =>
    exact ⟨leafObserved packed effects hmem step,same (leaf_table f step) past⟩

theorem memoized_writes (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (effects : Effects read v pre ds ops) (f : CacheEffects read v ds limit scopes ops cache)
    (depth : Nat) {hs h st k last ctx} (bound : readBindings (v.graph ds) hs = some ctx)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read st.2.2)
    (done : memoized read ids pre ops cache depth hs h st = some (k,last)) :
    Observation read v pre ds hs h k ∧ WritesFrom read v ds limit scopes st.2.2 last.2.2 := by
  induction depth generalizing hs h st k last ctx with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨result,ran,returned⟩ := Option.bind_eq_some_iff.mp done
    let keys := hs.map (fun i => ids[i.val])
    let q := LeafCache.request cache keys ctx h (st.1,st.2.1)
    cases sel : LeafCache.selectedScope cache keys h (st.1,st.2.1) with
    | mk scope start =>
      have key : q.key = (scope,h) := by simpa [q,sel] using LeafCache.selected_key cache keys ctx h (st.1,st.2.1)
      cases (SharedCache.execution sel).mp ran with
      | hit found =>
        cases returned
        obtain ⟨i,ranked⟩ := history_rank past found
        exact ⟨.reused (q:=q) bound past (f.request ranked bound) (key ▸ found),.same⟩
      | @stored r childTable out after _ row computed =>
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp computed
        obtain ⟨⟨ch,budget,s',tbl⟩,dispatched,ret⟩ := Option.bind_eq_some_iff.mp tail
        cases ret
        cases returned
        let P := WritesFrom read v ds limit scopes st.2.2
        have children {xs h s k last ctx} (bound : readBindings (v.graph ds) xs = some ctx)
            (prior : P s.2.2) (done : memoized read ids pre ops cache n xs h s = some (k,last)) :
            Observation read v pre ds xs h k ∧ P last.2.2 := by
          obtain ⟨obs,writes⟩ := ih bound (prior.history past) done
          exact ⟨obs,prior.trans writes⟩
        obtain ⟨⟨i,ranked⟩,obs,childWrites⟩ := dispatch_history (st:=(start.1,start.2,st.2.2)) live packed effects f
          P (fun a b => a.trans b) (@children) bound .same dispatched
        have typed := OrdinaryInference.typed live packed obs bound
        obtain ⟨_,_,_,outRead,_⟩ := typed
        have mem := read_mem f.covered outRead
        refine ⟨obs,?_⟩
        rw [← key]
        exact childWrites.store (f.request ranked bound) ⟨mem,OrdinaryInference.typed live packed obs bound⟩
      | refused _ _ _ => contradiction

theorem memoized_history (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (effects : Effects read v pre ds ops) (f : CacheEffects read v ds limit scopes ops cache)
    (depth : Nat) {hs h st k last ctx} (bound : readBindings (v.graph ds) hs = some ctx)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read st.2.2)
    (done : memoized read ids pre ops cache depth hs h st = some (k,last)) :
    Observation read v pre ds hs h k ∧ PhysicalHistory v ds (signature (v.graph ds)) limit scopes read last.2.2 := by
  obtain ⟨obs,writes⟩ := memoized_writes live packed effects f depth bound past done
  exact ⟨obs,writes.history past⟩

theorem from_empty (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (effects : Effects read v pre ds ops) (f : CacheEffects read v ds limit scopes ops cache)
    (bound : readBindings (v.graph ds) hs = some ctx)
    (done : memoized read ids pre ops cache depth hs h (budget,s,fun _ => none) = some (k,last)) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k ∧
    PhysicalHistory v ds (signature (v.graph ds)) limit scopes read last.2.2 := by
  obtain ⟨obs,history⟩ := memoized_history live packed effects f depth bound .empty done
  exact ⟨OrdinaryInference.typed live packed obs bound,history⟩

-- A pending outer judgment consumes this stored result. The earlier history
-- belongs to its incoming table; all hits inside the call follow from it.
structure StoredRun (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (limit : Nat) (scopes : Nat → Option Locals) (w : Write Locals Key) where
  State : Type
  ops : Operations (State × Table Key)
  cache : LeafCache.Primitives (Nat × State)
  effects : Effects read v pre ds ops
  primitives : CacheEffects read v ds limit scopes ops cache
  hs : List (Fin ids.length)
  context : readBindings (v.graph ds) hs = some w.request.context
  initial : Nat × (State × Table Key)
  history : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial.2.2
  submitted : LeafCache.request cache (hs.map (fun i => ids[i.val])) w.request.context w.request.term
    (initial.1,initial.2.1) = w.request
  depth : Nat
  result : SharedCache.Result (Nat × State) Unit
  ran : cachedStep read ids pre ops cache (memoized read ids pre ops cache depth)
    hs w.request.term initial = some result
  stored : result.event = .stored w.child

theorem stored_typing (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (m : StoredRun read v pre ds limit scopes w) :
    RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child := by
  have done : memoized read ids pre m.ops m.cache (m.depth+1) m.hs w.request.term m.initial =
      some (w.child,m.result.heap.1,m.result.heap.2,m.result.table) := by
    apply Option.bind_eq_some_iff.mpr
    exact ⟨m.result,m.ran,by simp [m.stored]⟩
  obtain ⟨obs,_⟩ := memoized_history live packed m.effects m.primitives _ m.context m.history done
  have typed := OrdinaryInference.typed live packed obs m.context
  obtain ⟨_,_,_,readOut,_⟩ := typed
  exact ⟨read_mem m.primitives.covered readOut,OrdinaryInference.typed live packed obs m.context⟩

#print axioms memoized_writes
#print axioms stored_typing
#print axioms memoized_history
#print axioms from_empty
end Omega.Strengthening.Runtime.RecursiveInference
