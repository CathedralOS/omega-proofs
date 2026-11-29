import ArenaOperations
import ComparisonHistory
import CheckFormedEffects
import ArenaTransforms
import ArenaAllocationLog
import RecordedScopes

namespace Omega.Strengthening.Runtime.ArenaComparison
open ArenaGrants StoredGraph CacheScope.Session RecursiveInference Omega.DriverFlow.Handles

abbrev Heap (σ : Type) := σ × Table Key
abbrev State (σ : Type) := Nat × Heap σ

-- For an ordinary universe, inferred_sort exposes the head of the returned
-- type on the current budget. Its numeric level supplies the delegated Pi call.
def sorted (ids : List Key) (read : Reader) (pre : List DeclarationEntry)
    (a : ArenaOperations σ) (st : State σ) (value : Key) :=
  CheckFormedEffects.sort ids read pre a.core.heads st value

def shared (ids : List Key) (read : Reader) (pre : List DeclarationEntry)
    (a : ArenaOperations σ) (_ : List Key) : Root.SortCall (Heap σ) :=
  fun st _ value => match st.bind (fun s => sorted ids read pre a s value) with
    | some (_,last) => (some last,.ok false)
    | none => (none,.error ())

-- A suspended comparator resumes with the returned handle from this child.
-- Certify just the stores the compiled child actually performed. A cache hit
-- has an empty write list, even if its input table already contains entries.
structure Child (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (a : ArenaOperations σ) (events : List ScopeSession.Event)
    (first : State σ) (bindings : List Key) (subject returned : Key) (last : State σ) where
  ranked : List (Fin ids.length)
  query : Request Locals Key
  stack : List (Slot Locals Key)
  writes : List (Write Locals Key)
  locals : ranked.map (fun i => ids[i.val]) = bindings
  context : readBindings (v.graph ds) ranked = some query.context
  term : query.term = subject
  run : Invocation Omega.DriverFlow.Handles.Compiled.operands Omega.DriverFlow.Compiled.program stack query
    first.2.2 ⟨.inferred returned,stack,last.2.2⟩ writes
  fresh : ∀ w ∈ writes, ∃ hs start,
    w.request.closed = (a.cache.required w.request.term start == some 0) ∧
    (w.request.closed = false → (⟨hs.map (fun i : Fin ids.length => ids[i.val]),w.request.localScope⟩ : ScopeSession.Event) ∈ events) ∧
    readBindings (v.graph ds) hs = some w.request.context ∧
    OrdinaryInference.Observation read v pre ds hs w.request.term w.child

theorem Child.recorded {read : Reader} {v : View ids} (live : reindex read ids = some v)
    (packed : projectDeclarations v pre = some ds) (covered : ∀ {h r}, read h = some r → h ∈ ids)
    (summary : ArenaSummary.Matches a limit read) (history : RecordedScopes.replay [] [] [] events = some edges)
    (child : Child read v pre ds a events st ks h k last) :
    InferredInComparison read v ds limit (ScopeHistory.registry v ds [] edges) st ks h k (some last) := by
  refine ⟨last,child.ranked,child.query,child.stack,child.writes,rfl,child.locals,child.context,child.term,child.run,?_⟩
  intro w member
  obtain ⟨hs,start,closed,opened,bound,seen⟩ := child.fresh w member
  have typed := OrdinaryInference.typed live packed seen bound
  obtain ⟨_,_,source,returned,_⟩ := OrdinaryInference.typed live packed seen bound
  have inside := List.idxOf_lt_length_iff.mpr (read_mem covered source)
  have ranked : rank ids w.request.term = some ⟨_,inside⟩ := by simp [rank,handle,inside]
  refine ⟨⟨_,ranked,?_,?_⟩,read_mem covered returned,typed⟩
  · change w.request.closed = (w.request.closed && _)
    rw [closed]
    exact summary.closed (ds:=ds) live ranked
  · intro flag
    obtain ⟨suffix,full,found⟩ := ((RecordedScopes.paths (before:=[]) (active:=[]) (fun _ _ h => by cases h) trivial history).2 _ (opened flag))
    change hs.map (fun i : Fin ids.length => ids[i.val]) = [] ++ suffix at full
    simp only [List.nil_append] at full
    change ScopeHistory.path edges w.request.localScope = some suffix at found
    change ScopeHistory.registry v ds [] edges w.request.localScope = some w.request.context
    simp [ScopeHistory.registry,found,← full,ScopeHistory.physical_bindings live hs bound]

-- Each inference callback belongs to the given comparison and returns its
-- new table. Normalization and allocation take the table at that return.
def calls (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (a : ArenaOperations σ)
    (infer : CheckFormedEffects.Infer (Heap σ)) (events : List ScopeSession.Event) :
    Omega.DriverFlow.PiProgram.Calls (Root.ComparisonState (Heap σ)) Key Nat where
  infer state ks h k final := ∃ st last, state = some st ∧ final = some last ∧
    infer st ks h = some (k,last) ∧ Nonempty (Child read v pre ds a events st ks h k last)
  sort state _ _ value level final := ∃ st, state = some st ∧
    match sorted ids read pre a st value with
    | some (l,last) => level = some l ∧ final = some last
    | none => level = none ∧ final = none
  insert state l h final := ∃ st last, state = some st ∧ final = some last ∧
    CheckFormedEffects.insertSort a.core.leaves st l = some (h,last)

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
    {ds : List (DeclRow (Fin ids.length))} {a : ArenaOperations σ}
    {infer : CheckFormedEffects.Infer (Heap σ)} {limit : Nat} {events : List ScopeSession.Event}

structure Evidence (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (a : ArenaOperations σ)
    (infer : CheckFormedEffects.Infer (Heap σ)) (limit : Nat) (events : List ScopeSession.Event) where
  allocations : ArenaAllocationLog.Receipt a limit read ids
  sortRow : ∀ {l s k t}, a.leaves.insertSort l s = some (k,t) → allocations.Allocated s t k (.sort l)
  piRow : ∀ {d b s k t}, a.insertPi d b s = some (k,t) → allocations.Allocated s t k (.pi d b)
  applyRow : ∀ {f x s k t}, a.insertApply f x s = some (k,t) → allocations.Allocated s t k (.apply f x)
  lifted : ∀ {b i s k t}, a.leaves.shift b (i+1) s = some (k,t) → ∃ raw,
    VariableWrites.checked (allocations.log.atHeap limit (allocations.position s).val).read
      (allocations.log.atHeap limit (allocations.position t).val).read i b k raw = true
  replaced : ∀ {b x s k t}, a.replace b x s = some (k,t) → ∃ body arg,
    BetaReadback.checked (allocations.log.atHeap limit (allocations.position s).val).read
      (allocations.log.atHeap limit (allocations.position t).val).read b x k body arg = true
  emptyLevels : ∀ {b s k t}, a.leaves.instantiate b s = (.ok k,t) → b = k
  compared : ∀ {xs st l r c last}, a.compare xs st l r c = some (true,last) →
    ∃ depth, Root.PiReceipt read pre v ds a.core.heads (shared ids read pre a)
      (calls read v pre ds a infer events) depth (some st) xs l r c true (some last)

def Evidence.effects (e : Evidence read v pre ds a infer limit events) : Effects read v pre ds a.core where
  leaves := a.leaf_reads {
    row := e.allocations.row
    inserted := fun h =>
      let row := e.allocations.allocated_read (e.sortRow h)
      ⟨e.allocations.covered row,row⟩
    shifted := fun h => ArenaTransforms.lift_from_log e.allocations (e.lifted h)
    emptyLevels := e.emptyLevels }
  heads := a.head_reads {
    emptyLevels := fun h => (e.emptyLevels (a.empty_result h)).symm
    substitute := fun h => (ArenaTransforms.replace_from_log e.allocations (e.replaced h)).2
    insert := fun h => e.allocations.allocated_read (e.applyRow h) }
  inserted := fun h => e.allocations.allocated_read (e.piRow (a.insertPi_call h))
  substituted := fun h => (ArenaTransforms.replace_from_log e.allocations (e.replaced (a.replace_call h))).1
  Levels := Nat
  sortCall := shared ids read pre a
  compared := calls read v pre ds a infer events
  comparison := e.compared

private theorem sort_table (run : sorted ids read pre a st h = some (l,last)) : last.2.2 = st.2.2 := by
  obtain ⟨⟨key,mid⟩,head,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases finish
  exact HeadMachine.normalizeFinite_preserves (G:=fun x : Heap σ => x.2 = st.2.2) (s:=st.2) (a.heads_table st.2.2) rfl head

theorem Evidence.callbacks (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (history : RecordedScopes.replay [] [] [] events = some edges)
    (e : Evidence read v pre ds a infer limit events) :
    ComparisonCallbacks e.effects limit (ScopeHistory.registry v ds [] edges) where
  inferred called := by
    obtain ⟨_,_,eq,rfl,_,⟨record⟩⟩ := called
    cases Option.some.inj eq
    exact record.recorded live packed e.allocations.covered e.allocations.summary history
  sorted := by
    intro st ks h k l f called
    obtain ⟨_,eq,ok⟩ := called
    cases Option.some.inj eq
    cases ran : sorted ids read pre a st k with
    | none => simp [ran] at ok
    | some pair =>
      obtain ⟨j,last⟩ := pair
      rw [ran] at ok
      exact ⟨last,ok.2,sort_table ran⟩
  inserted := by
    intro st l h f called
    obtain ⟨_,last,eq,rfl,run⟩ := called
    cases Option.some.inj eq
    obtain ⟨⟨key,after⟩,allocated,hit⟩ := Option.map_eq_some_iff.mp run
    cases hit
    exact ⟨_,rfl,a.allocation_table (row:=.sort l) allocated⟩
  shared := by
    intro st ks h k f run
    change shared ids read pre a ks (some st) h k = _ at run
    cases result : sorted ids read pre a st k with
    | none => simp [shared,result] at run
    | some pair =>
      obtain ⟨j,last⟩ := pair
      exact ⟨last,(by simpa [shared,result] using run.symm),sort_table result⟩
  heads := a.heads_table

theorem Evidence.writes (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (history : RecordedScopes.replay [] [] [] events = some edges)
    (e : Evidence read v pre ds a infer limit events)
    (ok : a.compare ks st x d c = some (true,last)) :
    WritesFrom read v ds limit (ScopeHistory.registry v ds [] edges) st.2.2 last.2.2 :=
  comparison_writes e.effects (e.callbacks live packed history) ok

#print axioms Child.recorded
#print axioms Evidence.callbacks
#print axioms Evidence.writes
end Omega.Strengthening.Runtime.ArenaComparison
