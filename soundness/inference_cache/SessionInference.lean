import RecursiveHistory
import ScopeSession

namespace Omega.Strengthening.Runtime.SessionInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference RecursiveInference Omega.DriverFlow.Handles

variable {limit : Nat} {scopes : Nat → Option Locals}
  {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {cache : LeafCache.Primitives (Nat × σ)}

def occurred (events : List ScopeSession.Event) (keys : List Key) (scope : Nat) : Bool :=
  decide (ScopeSession.Event.mk keys scope ∈ events)

-- Two cache instances may assign the same number to different binding stacks.
-- The run fixes both the initial stack and the source of every observed ID.
def evidence (live : reindex read ids = some v) (run : ScopeSession.Run base s events) :
    ScopeEvidence v ds (ScopeHistory.registry v ds base s.edges) cache where
  seen := occurred events
  opened := by
    intro hs ctx h i st _ bound _ found
    exact ScopeSession.final_lookup live run (of_decide_eq_true found) rfl bound

theorem inferred (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (run : ScopeSession.Run base s events) (effects : Effects read v pre ds ops)
    (f : CacheChanges read v ds limit (ScopeHistory.registry v ds base s.edges) ops cache)
    (bound : readBindings (v.graph ds) hs = some ctx)
    (done : scopeReplay read ids pre ops cache (occurred events) depth hs h (budget,heap,fun _ => none) = some (k,last)) :
    memoized read ids pre ops cache depth hs h (budget,heap,fun _ => none) = some (k,last) ∧
    PhysicalTyping read (signature (v.graph ds)) ctx h k ∧
    PhysicalHistory v ds (signature (v.graph ds)) limit (ScopeHistory.registry v ds base s.edges) read last.2.2 :=
  scoped_from_empty live packed effects f (evidence live run) bound done

-- A pending outer judgment consumes this stored result. The earlier history
-- belongs to its incoming table; all hits inside the call follow from it.
structure StoredRun (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (limit : Nat) (scopes : Nat → Option Locals) (w : Write Locals Key) where
  State : Type
  ops : Operations (State × Table Key)
  cache : LeafCache.Primitives (Nat × State)
  effects : Effects read v pre ds ops
  primitives : CacheChanges read v ds limit scopes ops cache
  base : List Key
  session : ScopeSession.State
  events : List ScopeSession.Event
  trace : ScopeSession.Run base session events
  registry : scopes = ScopeHistory.registry v ds base session.edges
  hs : List (Fin ids.length)
  context : readBindings (v.graph ds) hs = some w.request.context
  initial : Nat × (State × Table Key)
  history : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial.2.2
  submitted : LeafCache.request cache (hs.map (fun i => ids[i.val])) w.request.context w.request.term
    (initial.1,initial.2.1) = w.request
  depth : Nat
  result : SharedCache.Result (Nat × State) Unit
  scopeChecked : (cache.required w.request.term (initial.1,initial.2.1) == some 0 ||
    (occurred events) (hs.map (fun i => ids[i.val])) result.scope) = true
  ran : cachedStep read ids pre ops cache (scopeReplay read ids pre ops cache (occurred events) depth)
    hs w.request.term initial = some result
  stored : result.event = .stored w.child

theorem stored_typing (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (m : StoredRun read v pre ds limit scopes w) :
    RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child := by
  have done : scopeReplay read ids pre m.ops m.cache (occurred m.events) (m.depth+1) m.hs w.request.term m.initial =
      some (w.child,m.result.heap.1,m.result.heap.2,m.result.table) := by
    apply Option.bind_eq_some_iff.mpr
    exact ⟨m.result,m.ran,by simp [m.scopeChecked,m.stored,guard]⟩
  let log : ScopeEvidence v ds scopes m.cache := {
    seen := occurred m.events
    opened := by
      intro hs ctx h i st ranked bound flag found
      apply (congrFun m.registry _).trans
      exact (evidence (cache:=m.cache) live m.trace).opened ranked bound flag found }
  obtain ⟨obs,_⟩ := scoped_writes live packed m.effects m.primitives log _ m.context m.history done
  have typed := OrdinaryInference.typed live packed obs m.context
  obtain ⟨_,_,_,readOut,_⟩ := typed
  exact ⟨read_mem m.primitives.covered readOut,OrdinaryInference.typed live packed obs m.context⟩

#print axioms stored_typing
#print axioms evidence
#print axioms inferred
end Omega.Strengthening.Runtime.SessionInference
