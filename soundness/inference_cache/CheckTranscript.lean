import CheckCallLog
import CallAlignment
import CheckSession
import PhysicalScopeDriver
import ArenaComparison

namespace Omega.Strengthening.Runtime.CheckTranscript
open ArenaGrants StoredGraph CacheScope.Session RecursiveInference Omega.DriverFlow.Handles
open Omega.DriverFlow Omega.DriverFlow.RootCheck

-- The raw Check executes its supplied physical inference operation on the
-- same state as normalization and comparison. It does not take a replay depth.
structure Operations (σ : Type) where
  arena : ArenaOperations σ
  infer : CheckFormedEffects.Infer (σ × Table Key)

abbrev Operations.core (p : Operations σ) := p.arena.core
abbrev Operations.cache (p : Operations σ) := p.arena.cache

abbrev Select (σ : Type) := List DeclarationEntry → Key → Key → (Nat × σ) → Operations σ

def perform (read : Reader) (v : View ids) (choose : Select σ)
    (pre : List DeclarationEntry) (arity : Nat) (w goal : Key) (st : Root.ComparisonState σ) :
    Bool × Root.ComparisonState σ :=
  match arity,st,projectDeclarations v pre with
  | 0,some (budget,heap),some ds =>
      let p := choose pre w goal (budget,heap)
      let ops := CheckFormedEffects.ops read pre v ds p.core p.infer
      match CheckFormed.run ops (ids.idxOf w + 1) [] w goal (budget,heap,fun _ => none) with
      | some (.checked _,left,next,_) => (true,some (left,next))
      | some (.mismatch _ _,left,next,_) => (false,some (left,next))
      | none => (false,none)
  | _,_,_ => (false,none)

abbrev Events := List (CallTrace.Event Key Locals Key)

-- The trace determines both pieces of replay data: the deepest recorded call
-- and every open lookup's scope. Rust uses scope zero directly on closed keys.
def session (p : Operations σ) (log : Events) (f : CallAlignment.Calls) : CheckSession.Session σ :=
  ⟨p.core,p.cache,RecordedScopes.calls log,f.height⟩

-- Rust stores the largest required binder count in a u32.
abbrev bindingLimit : Nat := 2^32 - 1

structure Capture (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (p : Operations σ) (w goal : Key) where
  host : Host Key Locals Key
  log : PhysicalScopeDriver.Log Locals
  finalTable : Table Key
  writes : List (Write Locals Key)
  steps : PhysicalScopeDriver.Execution [] host (.ready (publicCheck w goal) [] (fun _ => none)) finalTable writes log
  edges : ScopeHistory.Edges
  scopeReturns : log.scopes [] edges
  arenaCalls : ArenaComparison.Evidence read v pre ds p.arena p.infer bindingLimit (RecordedScopes.calls log.events)

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
    {ds : List (DeclRow (Fin ids.length))} {p : Operations σ}

abbrev Capture.journal (c : Capture read v pre ds p w goal) := c.log.events

theorem Capture.changes (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds) (c : Capture read v pre ds p w goal) :
    CacheChanges read v ds bindingLimit (ScopeHistory.registry v ds [] c.edges) p.core p.cache where
  covered := c.arenaCalls.allocations.covered
  row := fun found => c.arenaCalls.allocations.row found
  closed := fun ranked => c.arenaCalls.allocations.summary.closed live ranked
  heads := p.arena.heads_table
  allocation := p.arena.allocation_table
  shift := p.arena.shift_table
  instantiate := p.arena.instantiate_table
  substitute := p.arena.substitute_table
  comparison := fun _ ok => c.arenaCalls.writes live packed (PhysicalScopeDriver.completed c.steps c.scopeReturns) ok

def Capture.evidence (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds) (c : Capture read v pre ds p w goal) (f : CallAlignment.Calls) :
    CheckSession.Evidence read v pre ds (session p c.journal f) :=
  ⟨bindingLimit,c.edges,PhysicalScopeDriver.completed c.steps c.scopeReturns,c.arenaCalls.effects,c.changes live packed⟩

theorem Capture.forest (c : Capture read v pre ds p w goal) :
    ∃ f, CallNesting.callForest (fun _ => none) c.journal = some f ∧
      CallNesting.Valid f (fun _ => none) c.finalTable ∧ f.events = c.journal ∧
      CallNesting.Measured c.host (.ready (publicCheck w goal) [] (fun _ => none)) c.finalTable c.writes
        (c.journal,CallNesting.levels 0 c.journal) ∧
      (CallNesting.levels 0 c.journal).foldr max 0 = f.height := by
  obtain ⟨f,found,valid,events,_,observed,height⟩ := CallNesting.compiled_forest (PhysicalScopeDriver.captured c.steps).1
  exact ⟨f,found,valid,events,observed,height⟩


abbrev Record (σ : Type) := CheckCallLog.Record (Nat × σ × Table Key) Key

-- Each inference callback in the compiled Check has its own position among
-- the top-level calls. Private comparisons may contribute intervening calls.
structure Supported {p : Operations σ} (c : Capture read v pre ds p w goal) (f : CallAlignment.Calls) (records : List (Record σ)) where
  call : (i : Fin records.length) →
    let r := records[i]
    CallAlignment.Call read v pre ds p.core p.cache (SessionInference.occurred (RecordedScopes.calls c.journal))
      f r.bindings r.term r.initial r.returned r.final
  ordered : ∀ i j, i.val < j.val → (call i).position < (call j).position

theorem Supported.replay {c : Capture read v pre ds p w goal} (s : Supported c f records) (member : r ∈ records) :
    r.replays (CheckSession.operations read pre v ds (session p c.journal f)).infer := by
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem member
  exact eq ▸ (s.call ⟨i,hi⟩).replays

-- The generated Check driver itself produces the record list. Certifying
-- those finite calls avoids assumptions about inference at unrelated states.
def Observed (read : Reader) (v : View ids) (choose : Select σ) : Prop :=
  ∀ {pre ds w goal start finish}, projectDeclarations v pre = some ds →
    perform read v choose pre 0 w goal (some start) = (true,finish) →
    let p := choose pre w goal start
    ∃ c : Capture read v pre ds p w goal, ∀ f, CallNesting.callForest (fun _ => none) c.journal = some f →
      ∀ ys last calls, CheckCallLog.check (CheckFormedEffects.ops read pre v ds p.core p.infer)
        (ids.idxOf w + 1) [] w goal (start.1,start.2,fun _ => none) = some (.checked ys,last,calls) →
        Nonempty (Supported c f calls)

theorem body_checked (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (observed : Observed read v choose) (done : perform read v choose pre 0 w goal st = (true,finish)) :
    CheckedHandles read (signature (v.graph ds)) w goal := by
  cases st with
  | none => simp [perform] at done
  | some input =>
    obtain ⟨budget,heap⟩ := input
    obtain ⟨capture,cover⟩ := observed packed done
    obtain ⟨forest,found,_,_,_,_⟩ := capture.forest
    cases ran : CheckFormed.run (CheckFormedEffects.ops read pre v ds (choose pre w goal (budget,heap)).core
        (choose pre w goal (budget,heap)).infer) (ids.idxOf w + 1) [] w goal (budget,heap,fun _ => none) with
    | none => simp [perform,packed,ran] at done
    | some pair =>
      obtain ⟨out,remaining,after,table⟩ := pair
      cases out with
      | mismatch => simp [perform,packed,ran] at done
      | checked ys =>
        obtain ⟨calls,logged,_,repeatAll⟩ := CheckCallLog.record_check ran
        obtain ⟨localRuns⟩ := cover forest found ys _ calls logged
        have again := repeatAll (CheckSession.operations read pre v ds
          (session (choose pre w goal (budget,heap)) capture.journal forest)).infer
          (fun _ h => localRuns.replay h)
        exact (CheckSession.checked live packed (capture.evidence live packed forest)
          CheckFormedSound.Bound.empty PhysicalHistory.empty again).1

theorem authorized (live : reindex read ids = some v) (decls : projectDeclarations v actual = some ds)
    (heads : HeadMachine.Operations σ) (calls : SignatureInvocations.Calls σ)
    (prim : HeadMachine.PrimitiveReads read heads) (entries : SignatureInvocations.InferenceEvidence read v calls)
    (observed : Observed read v choose)
    (signatureRun : SignatureLoop.checkSignature (SortCallback.operations read (Root.sortPhases ids read heads (SignatureInvocations.infer read heads calls)) (perform read v choose)) actual start =
      some (.accepted actual middle))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (root : perform read v choose actual 0 ids[h.val] ids[e.val] middle = (true,finish))
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants :=
  CheckSession.authorized_calls live decls heads calls prim entries (perform read v choose)
    (fun packed done => body_checked live packed observed done) signatureRun h e T requested root walk grants policy

#print axioms body_checked
#print axioms authorized
#print axioms Capture.changes
#print axioms Capture.forest
#print axioms Supported.replay
end Omega.Strengthening.Runtime.CheckTranscript
