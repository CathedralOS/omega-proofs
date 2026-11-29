import CallTrace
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

-- The driver trace supplies both tables. A fresh child starts at the table
-- found on the miss and finishes before its parent's RememberInference write.
structure FreshReturn (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (limit : Nat) (scopes : Nat → Option Locals)
    (r : Omega.DriverFlow.RootCheck.CallTrace.Returned Key Locals Key) where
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
  bindings : hs.map (fun i => ids[i.val]) = r.bindings
  context : readBindings (v.graph ds) hs = some r.request.context
  start : Nat × State
  selected : Nat × (Nat × State)
  selection : LeafCache.selectedScope cache r.bindings r.request.term start = selected
  submitted : LeafCache.request cache r.bindings r.request.context r.request.term start = r.request
  scopeChecked : (cache.required r.request.term start == some 0 || occurred events r.bindings selected.1) = true
  row : TermRow Key
  readRow : cache.read r.request.term selected.2 = some row
  depth : Nat
  finish : Nat × State
  computed : freshBody read ids pre ops (scopeReplay read ids pre ops cache (occurred events) depth)
    hs r.bindings r.request.term row r.initial selected.2 = some (.ok r.child,r.beforeStore,finish)

theorem returned_typing (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (m : FreshReturn read v pre ds limit scopes r)
    (history : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read r.initial)
    (miss : r.initial r.request.key = none) :
    RecordedRequest v ds limit scopes r.request ∧
    RecordedTyping ids read (signature (v.graph ds)) r.request.context r.request.term r.child := by
  let key := r.request.key
  have selectedKey : (m.selected.1,r.request.term) = key := by
    have eq := LeafCache.selected_key m.cache r.bindings r.request.context r.request.term m.start
    rw [m.submitted,m.selection] at eq
    exact eq.symm
  let log := evidence (v:=v) (ds:=ds) (cache:=m.cache) live m.trace
  let authentic : ScopeEvidence v ds scopes m.cache :=
    ⟨occurred m.events,fun ranked bound flag found => (congrFun m.registry _).trans (log.opened ranked bound flag found)⟩
  let st := (m.start.1,m.start.2,r.initial)
  let res : SharedCache.Result (Nat × m.State) Unit := ⟨m.selected.1,m.finish,put r.beforeStore key r.child,.stored r.child⟩
  have ran : cachedStep read ids pre m.ops m.cache (scopeReplay read ids pre m.ops m.cache (occurred m.events) m.depth)
      m.hs r.request.term st = some res := by
    unfold cachedStep
    rw [m.bindings]
    apply (SharedCache.execution m.selection).mpr
    simpa [res,selectedKey] using SharedCache.Execution.stored
      (scope:=m.selected.1) (selectedKey ▸ miss) m.readRow m.computed
  have done : scopeReplay read ids pre m.ops m.cache authentic.seen (m.depth+1) m.hs r.request.term st =
      some (r.child,res.heap.1,res.heap.2,res.table) := by
    apply Option.bind_eq_some_iff.mpr
    refine ⟨res,ran,?_⟩
    simp [res,authentic,m.bindings,m.scopeChecked,guard,st]
  obtain ⟨obs,_⟩ := scoped_writes live packed m.effects m.primitives authentic _ m.context history done
  have typed := OrdinaryInference.typed live packed obs m.context
  obtain ⟨_,_,_,outRead,_⟩ := typed
  have inside := List.idxOf_lt_length_iff.mpr (m.primitives.covered (m.primitives.row m.readRow))
  have ranked : rank ids r.request.term = some ⟨_,inside⟩ := by simp [rank,handle,inside]
  refine ⟨?_,read_mem m.primitives.covered outRead,OrdinaryInference.typed live packed obs m.context⟩
  have submitted : LeafCache.request m.cache (m.hs.map (fun i => ids[i.val])) r.request.context r.request.term m.start =
      r.request := m.bindings ▸ m.submitted
  apply submitted ▸ m.primitives.request ranked
  intro flag
  apply authentic.opened ranked m.context flag
  have scopeEq := open_scope ran flag
  change m.selected.1 = _ at scopeEq
  rw [← scopeEq,m.bindings]
  simpa [flag] using m.scopeChecked

#print axioms returned_typing
#print axioms evidence
#print axioms inferred
end Omega.Strengthening.Runtime.SessionInference
