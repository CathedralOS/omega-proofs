import WindowHead
import CheckProjection

namespace Omega.Strengthening.Runtime.PhysicalCheckReturn
open ArenaGrants StoredGraph CacheScope.Session RecursiveInference
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

-- All state-changing operations in the generated check act on the same
-- heap and inference table. Only the heap coordinate changes representation.
theorem Window.check_effects (f : Window σ) (raw : CheckTranscript.Operations σ)
    (read : Reader) (pre : List DeclarationEntry) (v : View ids) (ds : List (DeclRow (Fin ids.length))) :
    CheckProjection.Effects f.state (fun s => s.2.1 ≠ 0)
      (CheckFormedEffects.ops read pre v ds (f.operations raw).core (f.operations raw).infer)
      (CheckFormedEffects.ops read pre v ds raw.core raw.infer) where
  infer := by
    intro st xs h _ k last ok
    exact f.callback_return_live (fun s => raw.infer s xs h) ok
  compare := by
    intro st xs a d c _ yes last ok
    exact f.callback_return_live (fun s => raw.arena.compare xs s a d c) ok
  head := by
    intro st xs h live k last ok
    exact f.head_return raw live ok
  sort := by
    intro st xs h k live l last ok
    exact f.sort_return raw live ok
  insert := by
    intro st l _ k last ok
    exact f.insertSort_return raw ok
  row := by intros; rfl
  structural := by intros; rfl

abbrev Source.check (src : Source σ) (read : Reader) (v : View ids) : Body σ :=
  CheckTranscript.perform read v src.operations

-- Each check owns its finite set of primitive states. Evaluating the entry
-- and exit identifies the caller's actual heaps; the check also returns the
-- exact remaining budget. Distinct local states may share an arena cursor.
structure Execution (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (src : Source σ) (w goal : Key) (start finish : State σ)
    extends Invocation src pre w goal where
  exit : Fin (count+1)
  remaining : Nat
  input : start = some (budget,evaluate entry)
  output : finish = some (remaining,evaluate exit)
  table : Table Key
  restored : List Key
  records : List (CheckTranscript.Record toInvocation.toWindow.Index)
  logged : CheckCallLog.check (CheckFormedEffects.ops read pre v ds toInvocation.ops.core toInvocation.ops.infer)
    (ids.idxOf w + 1) [] w goal (budget,entry.succ,fun _ => none) =
      some (.checked restored,(remaining,exit.succ,table),records)

-- Typing additionally needs the compiled scheduler execution and the typed
-- inference calls at their actual positions in the returned journal.
structure Return (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (src : Source σ) (w goal : Key) (start finish : State σ)
    extends Execution read v pre ds src w goal start finish where
  capture : CheckTranscript.Capture read v pre ds toInvocation.ops w goal
  forest : CallAlignment.Calls
  parsed : CallNesting.callForest (fun _ => none) capture.journal = some forest
  supported : CheckTranscript.Supported capture forest records

variable {read : Reader} {src : Source σ}

-- The local check ran all of its primitives on represented heaps. Following
-- those same returns in the raw arena recovers every recursive inference
-- record, its incoming and outgoing table, and the public check's result.
theorem Execution.projected {v : View ids} (r : Execution read v pre ds src w goal start finish) :
    CheckCallLog.check (CheckFormedEffects.ops read pre v ds r.toInvocation.raw.core r.toInvocation.raw.infer)
      (ids.idxOf w + 1) [] w goal (r.budget,r.evaluate r.entry,fun _ => none) =
      some (.checked r.restored,(r.remaining,r.evaluate r.exit,r.table),r.records.map r.toInvocation.toWindow.record) ∧
    ∀ x ∈ r.records, x.initial.2.1 ≠ 0 ∧ x.final.2.1 ≠ 0 := by
  have sim := r.toInvocation.toWindow.check_effects r.toInvocation.raw read pre v ds
  exact (CheckProjection.check_projected sim (Fin.succ_ne_zero r.entry) r.logged).2

theorem Execution.actual {v : View ids} (r : Execution read v pre ds src w goal start finish)
    (packed : projectDeclarations v pre = some ds) :
    src.check read v pre 0 w goal start = (true,finish) := by
  have raw := CheckCallLog.erase_check r.projected.1
  apply (congrArg (fun st => src.check read v pre 0 w goal st) r.input).trans
  apply Eq.trans _ (congrArg (fun st => (true,st)) r.output.symm)
  simp only [Source.check,CheckTranscript.perform,packed]
  rw [show src.operations pre w goal (r.budget,r.evaluate r.entry) = r.toInvocation.raw from rfl,raw]

theorem Return.checked {v : View ids} (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (r : Return read v pre ds src w goal start finish) : CheckedHandles read (signature (v.graph ds)) w goal := by
  let sess := CheckTranscript.session r.toInvocation.ops r.capture.journal r.forest
  have again := CheckCallLog.replay_check r.logged (CheckSession.operations read pre v ds sess).infer
    (fun _ mem => r.supported.replay mem)
  exact (CheckSession.checked live packed (r.capture.evidence live packed r.forest)
    CheckFormedSound.Bound.empty PhysicalHistory.empty again).1

-- A changed returned budget or evaluated heap contradicts the very same
-- successful callback, even when two local states evaluate to one raw heap.
theorem Return.unique_output {v : View ids} (r : Return read v pre ds src w goal start finish)
    (packed : projectDeclarations v pre = some ds)
    (observed : src.check read v pre 0 w goal start = (true,some (left,after))) :
    left = r.remaining ∧ after = r.evaluate r.exit := by
  have eq := Option.some.inj ((congrArg Prod.snd (observed.symm.trans (r.actual packed))).trans r.output)
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

-- Match another reading of the completed inner journal to the public return.
-- A substituted exit heap or remaining budget cannot pass both observations.
theorem Return.recorded_output {v : View ids} (r : Return read v pre ds src w goal start finish)
    {remaining : Nat} {exit : Fin (r.count+1)} {table : Table Key}
    {records : List (CheckTranscript.Record r.toInvocation.toWindow.Index)}
    (packed : projectDeclarations v pre = some ds)
    (physical : src.check read v pre 0 w goal start = (true,some (left,heap)))
    (logged : CheckCallLog.check (CheckFormedEffects.ops read pre v ds r.toInvocation.ops.core r.toInvocation.ops.infer)
      (ids.idxOf w + 1) [] w goal (r.budget,r.entry.succ,fun _ => none) =
        some (.checked ys,(remaining,exit.succ,table),records)) :
    left = remaining ∧ heap = r.evaluate exit := by
  have eq := Option.some.inj (r.logged.symm.trans logged)
  have budgetEq := congrArg (fun x => x.2.1.1) eq
  have exitEq := congrArg (fun x => x.2.1.2.1) eq
  obtain ⟨leftEq,heapEq⟩ := r.unique_output packed physical
  exact ⟨leftEq.trans budgetEq,heapEq.trans (congrArg r.evaluate (Fin.succ_inj.mp exitEq))⟩

-- The external callback and the raw operations used for this invocation both
-- returned checked with the same remaining budget and the same physical heap.
theorem Return.raw_output {v : View ids} (r : Return read v pre ds src w goal start finish)
    (packed : projectDeclarations v pre = some ds) :
    src.check read v pre 0 w goal start = (true,some (r.remaining,r.evaluate r.exit)) ∧
    CheckFormed.run (CheckFormedEffects.ops read pre v ds r.toInvocation.raw.core r.toInvocation.raw.infer)
      (ids.idxOf w + 1) [] w goal (r.budget,r.evaluate r.entry,fun _ => none) =
      some (.checked r.restored,r.remaining,r.evaluate r.exit,r.table) :=
  ⟨r.output ▸ r.actual packed,CheckCallLog.erase_check r.projected.1⟩

structure Entry (σ : Type) where
  pre : List DeclarationEntry
  arity : Nat
  witness : Key
  goal : Key
  start : State σ
  finish : State σ

def observeRow (op : SignatureLoop.Operations (State σ)) (pre : List DeclarationEntry)
    (e : DeclarationEntry) (s : State σ) : (Bool × State σ) × Option (Entry σ) :=
  match op.inferSort pre e.levelArity e.type s with
  | (none,mid) => ((false,mid),none)
  | (some _,mid) => match e.body with
    | none => ((true,mid),none)
    | some w =>
      let (ok,after) := op.checkBody pre e.levelArity w e.type mid
      ((ok,after),some ⟨pre,e.levelArity,w,e.type,mid,after⟩)

private theorem observed_row (op : SignatureLoop.Operations (State σ)) (pre e s) :
    SignatureLoop.row op pre e s = some (observeRow op pre e s).1 := by
  rw [SignatureLoop.row_schedule]
  cases sort : op.inferSort pre e.levelArity e.type s with | mk l mid =>
    cases l <;> cases src : e.body <;> simp [observeRow,sort,src]

-- Follow the actual signature call from its initial state. A declaration
-- without a body makes no request. Failed rows stop the traversal.
def calls (op : SignatureLoop.Operations (State σ)) (pre : List DeclarationEntry) :
    List DeclarationEntry → State σ → List (Entry σ)
  | [],_ => []
  | e::es,s =>
    if e.ordinary then
      let (result,invoked) := observeRow op pre e s
      if result.1 then invoked.toList ++ calls op (pre++[e]) es result.2 else []
    else []

-- Restrict a callback to the specific inputs and outputs named by this run.
-- This auxiliary function lets authorized_calls use a universal contract
-- while the caller supplies evidence only for the finite list above.
private noncomputable def restricted (body : Body σ) (allow : List (Entry σ)) : Body σ := by
  classical
  exact fun pre arity w goal start =>
    let ans := body pre arity w goal start
    if (Entry.mk pre arity w goal start ans.2) ∈ allow then ans else (false,ans.2)

private theorem included (body : Body σ) (allow : List (Entry σ)) {q : Entry σ} (mem : q ∈ allow)
    (ok : body q.pre q.arity q.witness q.goal q.start = (true,q.finish)) :
    restricted body allow q.pre q.arity q.witness q.goal q.start = (true,q.finish) := by
  cases q
  simp_all [restricted]

private theorem row_replayed (op : SignatureLoop.Operations (State σ)) (allow : List (Entry σ))
    (pre e s) (ok : observeRow op pre e s = ((true,last),invoked))
    (cover : ∀ q ∈ invoked.toList, q ∈ allow) :
    SignatureLoop.row {op with checkBody := restricted op.checkBody allow} pre e s = some (true,last) := by
  rw [SignatureLoop.row_schedule]
  cases sort : op.inferSort pre e.levelArity e.type s with | mk l mid =>
    cases l with
    | none => simp [observeRow,sort] at ok
    | some level =>
      cases src : e.body with
      | none =>
        simp [observeRow,sort,src] at ok
        simpa [sort,src] using ok.1
      | some w =>
        cases call : op.checkBody pre e.levelArity w e.type mid with | mk verdict after =>
          cases verdict with
          | false => simp [observeRow,sort,src,call] at ok
          | true =>
            simp [observeRow,sort,src,call] at ok
            obtain ⟨rfl,rfl⟩ := ok
            simpa [sort,src] using
              (included op.checkBody allow (q:=⟨pre,e.levelArity,w,e.type,mid,after⟩)
                (cover _ (by simp)) call)

private theorem signature_replayed (op : SignatureLoop.Operations (State σ)) (allow : List (Entry σ))
    (pre es : List DeclarationEntry)
    (ok : SignatureLoop.extendSignature op pre es s = some (.accepted allRows last))
    (cover : ∀ q ∈ calls op pre es s, q ∈ allow) :
    SignatureLoop.extendSignature {op with checkBody := restricted op.checkBody allow} pre es s =
      some (.accepted allRows last) := by
  induction es generalizing pre s with
  | nil => exact ok
  | cons e es ih =>
    cases kind : e.ordinary with
    | false => simp [SignatureLoop.extendSignature,kind] at ok
    | true =>
      cases obs : observeRow op pre e s with | mk result invoked =>
        obtain ⟨verdict,after⟩ := result
        have row := (observed_row op pre e s).trans (congrArg (fun x => some x.1) obs)
        cases verdict with
        | false => simp [SignatureLoop.extendSignature,kind,row,SignatureProgram.step] at ok
        | true =>
          have tail := ih (pre++[e]) (s:=after)
            (by simpa [SignatureLoop.extendSignature,kind,row,SignatureProgram.step] using ok)
            (fun q mem => cover q (by simp [calls,kind,obs,mem]))
          have replay := row_replayed op allow pre e s obs (fun q mem => cover q (by simp [calls,kind,obs,mem]))
          simpa [SignatureLoop.extendSignature,kind,replay,SignatureProgram.step] using tail

private theorem restricted_checked {v : View ids} (live : reindex read ids = some v)
    (allow : List (Entry σ)) (body : Body σ)
    (receipts : ∀ q ∈ allow, q.arity = 0 → ∀ {rows}, projectDeclarations v q.pre = some rows →
      Nonempty (Return read v q.pre rows src q.witness q.goal q.start q.finish))
    (packed : projectDeclarations v pre = some ds)
    (done : restricted body allow pre 0 w goal start = (true,finish)) :
    CheckedHandles read (signature (v.graph ds)) w goal := by
  classical
  cases raw : body pre 0 w goal start with | mk good last =>
    let q : Entry σ := ⟨pre,0,w,goal,start,last⟩
    by_cases mem : q ∈ allow
    · have equal : (good,last) = (true,finish) := by
        simpa [restricted,raw,show Entry.mk pre 0 w goal start last ∈ allow from mem] using done
      cases equal
      obtain ⟨r⟩ := receipts q mem rfl packed
      exact r.checked live packed
    · simp [restricted,raw,show Entry.mk pre 0 w goal start last ∉ allow from mem] at done

def Source.sortCalls (src : Source σ) (calls : SignatureInvocations.Calls σ) : SignatureInvocations.Calls σ :=
  {calls with insertSort := fun l => src.arena.insert (.sort l)}

abbrev signatureOp (read : Reader) (ids : List Key) (src : Source σ)
    (sortCalls : SignatureInvocations.Calls σ) (body : Body σ) :=
  SortCallback.operations read (Root.sortPhases ids read src.arena.heads (SignatureInvocations.infer read src.arena.heads (src.sortCalls sortCalls))) body

theorem authorized_external (live : reindex read ids = some v) (decls : projectDeclarations v actual = some ds)
    (src : Source σ) (sortCalls : SignatureInvocations.Calls σ)
    (prim : HeadMachine.PrimitiveReads read src.arena.heads)
    (entries : SignatureInvocations.InferenceEvidence read v (src.sortCalls sortCalls))
    (signatureRun : SignatureLoop.checkSignature (signatureOp read ids src sortCalls (src.check read v)) actual start =
      some (.accepted actual middle))
    (signatureBodies : ∀ q ∈ calls (signatureOp read ids src sortCalls (src.check read v)) [] actual start,
      q.arity = 0 → ∀ {rows}, projectDeclarations v q.pre = some rows →
      Nonempty (Return read v q.pre rows src q.witness q.goal q.start q.finish))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (root : Return read v actual ds src ids[h.val] ids[e.val] middle finish)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat)
    (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  let checkBody := src.check read v
  let op := signatureOp read ids src sortCalls checkBody
  let rootEntry : Entry σ := ⟨actual,0,ids[h.val],ids[e.val],middle,finish⟩
  let allow := rootEntry :: calls op [] actual start
  have rootMem : rootEntry ∈ allow := List.mem_cons_self
  have replay := signature_replayed op allow [] actual signatureRun
    (fun q mem => List.mem_cons_of_mem _ mem)
  apply CheckSession.authorized_calls live decls src.arena.heads (src.sortCalls sortCalls) prim entries (restricted checkBody allow)
    (restricted_checked (src:=src) live allow checkBody ?_) replay h e T requested
    (included checkBody allow rootMem (root.actual decls)) walk grants policy
  intro q existsIn zero rows packed
  rcases List.mem_cons.mp existsIn with eq | rest
  · subst q
    have same : ds = rows := Option.some.inj (decls.symm.trans packed)
    exact same ▸ ⟨root⟩
  · exact signatureBodies q rest zero packed

#print axioms Window.restrict_exact
#print axioms Window.insert_exact
#print axioms Window.allocator_law
#print axioms Window.scope_exact
#print axioms Window.instantiate_exact
#print axioms Window.duplicate_and_absent
#print axioms Invocation.allocator_law
#print axioms Window.reads
#print axioms Window.outside
#print axioms Window.check_effects
#print axioms Execution.projected
#print axioms Execution.actual
#print axioms Return.raw_output
#print axioms Return.checked
#print axioms Return.unique_output
#print axioms Return.recorded_output
#print axioms authorized_external
end Omega.Strengthening.Runtime.PhysicalCheckReturn
