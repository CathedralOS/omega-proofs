import LeafCacheExecution
import PhysicalApplicationMiss
import RecursiveBinder
import SharedCacheExecution

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference

abbrev Child (n : Nat) (σ : Type) :=
  List (Fin n) → Key → (Nat × σ) → Option (Key × (Nat × σ))

structure Operations (σ : Type) where
  leaves : LeafCache.Primitives σ
  heads : HeadMachine.Operations σ
  insertPi : Key → Key → σ → Option (Key × σ)
  compare : List Key → (Nat × σ) → Key → Key → Key → Option (Bool × (Nat × σ))
  replace : Key → Key → σ → Option (Key × σ)

def allocate (ops : Operations σ) : TermRow Key → σ → Option (Key × σ)
  | .sort l => ops.leaves.insertSort l
  | .pi d b => ops.insertPi d b
  | _ => fun _ => none

def app (ids : List Key) (ops : Operations σ) (child : Child ids.length σ)
    (hs : List (Fin ids.length)) : Application.Calls σ where
  infer := fun s h => child hs h s
  insert := ops.leaves.insertSort
  compare := ops.compare (hs.map (fun i => ids[i.val]))
  replace := ops.replace

-- These are effects of the primitive operations on the shared physical state.
-- Recursive inference has no contract here: the driver computes each child.
structure Effects (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (ops : Operations σ) where
  leaves : LeafCache.PrimitiveReads read ids ops.leaves
  heads : HeadMachine.PrimitiveReads read ops.heads
  inserted : ∀ {a b s k next}, ops.insertPi a b s = some (k,next) → read k = some (.pi a b)
  Levels : Type
  sortCall : List Key → Root.SortCall σ
  compared : Omega.DriverFlow.PiProgram.Calls (Root.ComparisonState σ) Key Levels
  comparison : ∀ {hs st x d c out}, ops.compare hs st x d c = some (true,out) →
    ∃ depth, Root.PiReceipt read pre v ds ops.heads sortCall compared depth (some st) hs x d c true (some out)
  substituted : ∀ {B a s k next}, ops.replace B a s = some (k,next) → (BetaReadback.Event.mk B a k).Valid read

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {ops : Operations σ}

private theorem retained {next : σ} (e : Effects read v pre ds ops)
    (call : allocate ops row s = some (k,next)) : read k = some row := by
  cases row <;> simp only [allocate] at call
  all_goals first | exact (e.leaves.inserted call).2 | exact e.inserted call | contradiction

private def applicationEffects (e : Effects read v pre ds ops)
    (children : ∀ {hs h s k next}, child hs h s = some (k,next) → Observation read v pre ds hs h k)
    (hs : List (Fin ids.length)) : Application.Contracts read v pre ds hs ops.heads (app ids ops child hs) where
  primitives := e.heads
  infer := fun _ _ _ _ ok => children ok
  insert := fun _ _ _ _ ok => (e.leaves.inserted ok).2
  Levels := e.Levels
  sortCall := e.sortCall
  compared := e.compared
  compare := fun _ _ _ _ _ ok => e.comparison ok
  replace := fun _ _ _ _ _ ok => e.substituted ok

private def leaf (ops : Operations σ) (pre : List DeclarationEntry) (ids : List Key)
    (hs : List (Fin ids.length)) (h : Key) (s : Nat × σ) : Option (Key × (Nat × σ)) := do
  let row ← ops.leaves.read h s.2
  let (.ok k,next) ← LeafCache.compute ops.leaves pre (hs.map (fun i => ids[i.val])) row s.2 | none
  return (k,s.1,next)

private theorem leafObserved (packed : projectDeclarations v pre = some ds) (e : Effects read v pre ds ops)
    (tracked : h ∈ ids) (done : leaf ops pre ids hs h s = some (k,last)) : Observation read v pre ds hs h k := by
  obtain ⟨r,rr,tail⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨answer,after⟩,computed,ret⟩ := Option.bind_eq_some_iff.mp tail
  cases answer with
  | error => contradiction
  | ok result =>
    cases ret
    exact (LeafCache.compute_observed packed e.leaves tracked rr computed).2

def applied (read : Reader) (ids : List Key) (pre : List DeclarationEntry) (ops : Operations σ)
    (child : Child ids.length σ) (hs : List (Fin ids.length)) (h : Key) (st : Nat × σ) : Option (Key × (Nat × σ)) := do
  let (.returned k,last) ← Application.runAt read ids pre ops.heads (app ids ops child hs) st h | none
  return (k,last)

private theorem applicationObserved (e : Effects read v pre ds ops)
    (children : ∀ {hs h s k next}, child hs h s = some (k,next) → Observation read v pre ds hs h k)
    (done : applied read ids pre ops child hs h st = some (k,last)) : Observation read v pre ds hs h k := by
  obtain ⟨⟨answer,after⟩,run,ok⟩ := Option.bind_eq_some_iff.mp done
  cases answer <;> try contradiction
  cases ok
  exact Application.observed (applicationEffects e children hs) run

-- One fresh request can call a recursive driver that also handles cache hits.
-- It receives the current binder prefix and remaining budget on every call.
def dispatch (read : Reader) (ids : List Key) (pre : List DeclarationEntry) (ops : Operations σ)
    (child : Child ids.length σ) (hs : List (Fin ids.length)) (h : Key) (row : TermRow Key) (st : Nat × σ) := do
  let _ ← rank ids h
  match row with
  | .pi .. | .lambda .. => RecursiveBinder.runAt ids read pre ops.heads (allocate ops) child hs h st
  | .apply .. => applied read ids pre ops child hs h st
  | _ => leaf ops pre ids hs h st

def step (read : Reader) (ids : List Key) (pre : List DeclarationEntry) (ops : Operations σ)
    (child : Child ids.length σ) : Child ids.length σ := fun hs h st => do
  let row ← read h
  dispatch read ids pre ops child hs h row st

theorem step_observed (packed : projectDeclarations v pre = some ds) (e : Effects read v pre ds ops)
    (children : ∀ {hs h s k next}, child hs h s = some (k,next) → Observation read v pre ds hs h k)
    (done : step read ids pre ops child hs h s = some (k,last)) : Observation read v pre ds hs h k := by
  obtain ⟨row,_,tail⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨i,ranked,branch⟩ := Option.bind_eq_some_iff.mp tail
  have tracked : h ∈ ids := rank_sound ranked ▸ List.getElem_mem i.isLt
  cases row <;> first
    | exact RecursiveBinder.observed (allocate:=allocate ops) (child:=child)
        e.heads children (fun ok => retained e ok) branch
    | exact applicationObserved e children branch
    | exact leafObserved packed e tracked branch

-- This specialization executes fresh requests throughout. The bound limits
-- call depth; siblings share the Rust contraction budget and primitive state.
def run (read : Reader) (ids : List Key) (pre : List DeclarationEntry) (ops : Operations σ)
    : Nat → Child ids.length σ
  | 0 => fun _ _ _ => none
  | depth+1 => step read ids pre ops (run read ids pre ops depth)

theorem observed (packed : projectDeclarations v pre = some ds) (e : Effects read v pre ds ops)
    (depth : Nat) {hs h s k last} (done : run read ids pre ops depth hs h s = some (k,last)) :
    Observation read v pre ds hs h k := by
  induction depth generalizing hs h s k last with
  | zero => contradiction
  | succ _ ih => exact step_observed packed e (@ih) done

theorem typed (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (e : Effects read v pre ds ops) (context : readBindings (v.graph ds) hs = some ctx)
    (done : run read ids pre ops depth hs h s = some (k,last)) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k :=
  OrdinaryInference.typed live packed (observed packed e depth done) context

-- The compiled cache wrapper passes the table to the fresh computation.
-- Each nested call can update that table through the shared primitive state.
def freshBody (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations (σ × Omega.DriverFlow.Handles.Table Key))
    (child : Child ids.length (σ × Omega.DriverFlow.Handles.Table Key)) (hs : List (Fin ids.length)) :
    SharedCache.Fresh (Nat × σ) Unit := fun bindings h row table st => do
  guard (bindings = hs.map (fun i => ids[i.val]))
  let (k,budget,s,after) ← dispatch read ids pre ops child hs h row (st.1,st.2,table)
  return (.ok k,after,(budget,s))

def cachedStep (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations (σ × Omega.DriverFlow.Handles.Table Key)) (cache : LeafCache.Primitives (Nat × σ))
    (child : Child ids.length (σ × Omega.DriverFlow.Handles.Table Key)) (hs : List (Fin ids.length)) (h : Key)
    (st : Nat × (σ × Omega.DriverFlow.Handles.Table Key)) :=
  SharedCache.run cache (freshBody read ids pre ops child hs) (hs.map (fun i => ids[i.val]))
    h st.2.2 (st.1,st.2.1)

-- Successful calls return the table left by the entire subtree. A missing
-- observation, a refusal or exhaustion of replay depth yields no success.
def replay (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations (σ × Omega.DriverFlow.Handles.Table Key)) (cache : LeafCache.Primitives (Nat × σ))
    (permit : List (Fin ids.length) → Nat → Key → Key → Bool) : Nat → Child ids.length (σ × Omega.DriverFlow.Handles.Table Key)
  | 0 => fun _ _ _ => none
  | depth+1 => fun hs h st => do
    let r ← cachedStep read ids pre ops cache (replay read ids pre ops cache permit depth) hs h st
    match r.event with
    | .hit k => if permit hs r.scope h k then return (k,r.heap.1,r.heap.2,r.table) else none
    | .stored k => return (k,r.heap.1,r.heap.2,r.table)
    | .refused _ => none

def memoized (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations (σ × Omega.DriverFlow.Handles.Table Key)) (cache : LeafCache.Primitives (Nat × σ)) :=
  replay read ids pre ops cache (fun _ _ _ _ => true)

-- A hit can reuse a recorded writer across contexts when both requests
-- select the same closed term. The original history establishes its type.
def Hit (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (xs : List (Fin ids.length)) (scope : Nat) (h k : Key) : Prop :=
  ∃ (q : Omega.DriverFlow.Handles.Request Locals Key) (limit : Nat) (scopes : Nat → Option Locals) (past : Omega.DriverFlow.Handles.Table Key),
    q.term = h ∧ q.key = (scope,h) ∧ readBindings (v.graph ds) xs = some q.context ∧
    RecordedRequest v ds limit scopes q ∧ PhysicalHistory v ds (signature (v.graph ds)) limit scopes read past ∧
    past q.key = some k

private theorem hitObserved {scope : Nat} (hit : Hit read v ds hs scope h k) : Observation read v pre ds hs h k := by
  obtain ⟨q,_,_,_,rfl,_,bound,wanted,past,found⟩ := hit
  exact .reused bound past wanted found

private theorem bodyObserved {ops : Operations (σ × Omega.DriverFlow.Handles.Table Key)}
    (packed : projectDeclarations v pre = some ds) (e : Effects read v pre ds ops)
    (children : ∀ {xs h s k last}, child xs h s = some (k,last) → Observation read v pre ds xs h k)
    (row : read h = some r)
    (done : freshBody read ids pre ops child hs keys h r table st = some (ans,m,last)) :
    match ans with | .ok k => Observation read v pre ds hs h k | .error _ => False := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨k,budget,s',after⟩,computed,ret⟩ := Option.bind_eq_some_iff.mp tail
  cases ret
  exact step_observed packed e children (Option.bind_eq_some_iff.mpr ⟨_,row,computed⟩)

theorem cached_observed {ops : Operations (σ × Omega.DriverFlow.Handles.Table Key)} {cache : LeafCache.Primitives (Nat × σ)}
    (packed : projectDeclarations v pre = some ds) (e : Effects read v pre ds ops)
    (children : ∀ {xs h s k last}, child xs h s = some (k,last) → Observation read v pre ds xs h k)
    (readRow : ∀ {h s r}, cache.read h s = some r → read h = some r)
    (bound : readBindings (v.graph ds) hs = some ctx)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read table)
    (wanted : RecordedRequest v ds limit scopes (LeafCache.request cache (hs.map (fun i => ids[i.val])) ctx h st))
    (ran : cachedStep read ids pre ops cache child hs h (st.1,st.2,table) = some result) :
    match result.event with
    | .hit k | .stored k => Observation read v pre ds hs h k
    | .refused _ => False := by
  let keys := hs.map (fun i => ids[i.val])
  cases sel : LeafCache.selectedScope cache keys h st with | mk scope start =>
    have key : (LeafCache.request cache keys ctx h st).key = (scope,h) := by
      simpa [sel] using LeafCache.selected_key cache keys ctx h st
    cases (SharedCache.execution sel).mp ran with
    | hit found => exact .reused (q:=LeafCache.request cache keys ctx h st) bound past wanted (key ▸ found)
    | stored _ row done | refused _ row done => exact bodyObserved packed e children (readRow row) done

-- Replay reconstructs every fresh child. Its only per-hit input identifies a
-- previously justified physical result for this lookup and this binder prefix.
theorem replay_observed {ops : Operations (σ × Omega.DriverFlow.Handles.Table Key)}
    {cache : LeafCache.Primitives (Nat × σ)}
    (packed : projectDeclarations v pre = some ds) (e : Effects read v pre ds ops)
    (tickets : ∀ {xs scope h k}, permit xs scope h k = true → Hit read v ds xs scope h k)
    (depth : Nat) (readRow : ∀ {h s r}, cache.read h s = some r → read h = some r)
    {hs h st k last} (done : replay read ids pre ops cache permit depth hs h st = some (k,last)) :
    Observation read v pre ds hs h k := by
  induction depth generalizing hs h st k last with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨result,ran,tail⟩ := Option.bind_eq_some_iff.mp done
    cases sel : LeafCache.selectedScope cache (hs.map (fun i => ids[i.val])) h (st.1,st.2.1) with
    | mk scope start =>
      cases (SharedCache.execution sel).mp ran with
      | @hit out found =>
        by_cases permitted : permit hs scope h out = true
        · simp [permitted] at tail
          obtain ⟨rfl,rfl⟩ := tail
          exact hitObserved (tickets permitted)
        · simp [permitted] at tail
      | stored miss row body =>
        cases tail
        exact bodyObserved packed e (@ih) (readRow row) body
      | refused _ _ _ => contradiction

-- A pending parent records the value from a fresh call. Its children may
-- have reused earlier entries; the root of this record must itself store.
structure Miss (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (w : Omega.DriverFlow.Handles.Write Locals Key) where
  State : Type
  ops : Operations (State × Omega.DriverFlow.Handles.Table Key)
  cache : LeafCache.Primitives (Nat × State)
  effects : Effects read v pre ds ops
  row : ∀ {h s r}, cache.read h s = some r → read h = some r
  permit : List (Fin ids.length) → Nat → Key → Key → Bool
  tickets : ∀ {xs scope h k}, permit xs scope h k = true → Hit read v ds xs scope h k
  hs : List (Fin ids.length)
  context : readBindings (v.graph ds) hs = some w.request.context
  initial : Nat × (State × Omega.DriverFlow.Handles.Table Key)
  submitted : LeafCache.request cache (hs.map (fun i => ids[i.val])) w.request.context w.request.term
    (initial.1,initial.2.1) = w.request
  depth : Nat
  result : SharedCache.Result (Nat × State) Unit
  ran : cachedStep read ids pre ops cache (replay read ids pre ops cache permit depth)
    hs w.request.term initial = some result
  stored : result.event = .stored w.child

theorem miss_observed (packed : projectDeclarations v pre = some ds)
    (m : Miss read v pre ds w) : Observation read v pre ds m.hs w.request.term w.child := by
  obtain ⟨S,ops,cache,e,rowOK,permit,tickets,hs,_,initial,_,depth,res,ran,stored⟩ := m
  cases sel : LeafCache.selectedScope cache (hs.map (fun i => ids[i.val])) w.request.term
      (initial.1,initial.2.1) with | mk scope start =>
    cases (SharedCache.execution sel).mp ran with
    | hit _ | refused _ _ _ => contradiction
    | stored _ row body =>
      cases stored
      exact bodyObserved packed e
        (fun done => replay_observed packed e tickets depth rowOK done) (rowOK row) body

#print axioms miss_observed
#print axioms replay_observed
#print axioms cached_observed
#print axioms step_observed
#print axioms observed
#print axioms typed
end Omega.Strengthening.Runtime.RecursiveInference
