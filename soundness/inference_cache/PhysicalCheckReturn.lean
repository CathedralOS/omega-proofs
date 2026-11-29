import CheckTranscript

namespace Omega.Strengthening.Runtime.PhysicalCheckReturn
open ArenaGrants StoredGraph CacheScope.Session RecursiveInference
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

abbrev State (σ : Type) := Root.ComparisonState σ
abbrev Body (σ : Type) := List DeclarationEntry → Nat → Key → Key → State σ → Bool × State σ

-- Arena storage is shared across declaration checks. Lazy calls can depend on
-- the declaration prefix, question and incoming budget/heap for this check.
structure LazyCalls (σ : Type) where
  compare : List Key → (Nat × σ × Table Key) → Key → Key → Key → Option (Bool × (Nat × σ × Table Key))
  infer : CheckFormedEffects.Infer (σ × Table Key)

structure Source (σ : Type) where
  arena : ArenaOperations σ
  choose : List DeclarationEntry → Key → Key → (Nat × σ) → LazyCalls σ

def Source.operations (src : Source σ) (pre : List DeclarationEntry) (w goal : Key) (start : Nat × σ) :
    CheckTranscript.Operations σ :=
  let callbacks := src.choose pre w goal start
  ⟨{ src.arena with compare := callbacks.compare },callbacks.infer⟩

structure Window (σ : Type) where
  count : Nat
  evaluate : Fin (count+1) → σ
  decideHeap : DecidableEq σ

namespace Window

abbrev Index (f : Window σ) := Fin (f.count+2)

-- Local zero is reserved for a total primitive that returned a heap outside
-- this window. No state-changing operation can take zero back to a live index.
def heap (f : Window σ) : f.Index → σ := Fin.cases (f.evaluate 0) f.evaluate

def locate (f : Window σ) (h : σ) : Option (Fin (f.count+1)) :=
  letI := f.decideHeap
  (List.finRange (f.count+1)).find? (fun j => decide (f.evaluate j = h))

theorem locate_sound {f : Window σ} {j : Fin (f.count+1)} (ok : f.locate h = some j) : f.evaluate j = h := by
  letI := f.decideHeap
  exact of_decide_eq_true (List.find?_some (p:=fun index => decide (f.evaluate index = h)) ok)

theorem locate_complete {f : Window σ} (j : Fin (f.count+1)) : ∃ k, f.locate (f.evaluate j) = some k := by
  letI := f.decideHeap
  cases hit : f.locate (f.evaluate j) with
  | some k => exact ⟨k,rfl⟩
  | none =>
    have missing := List.find?_eq_none.mp hit j (List.mem_finRange j)
    exact False.elim (missing (decide_eq_true rfl))

def restrict (f : Window σ) (call : σ → Option (α × σ)) (i : f.Index) : Option (α × f.Index) := do
  if i = 0 then none else
    let (x,after) ← call (f.heap i)
    let j ← f.locate after
    return (x,j.succ)

-- Even when several positions evaluate to the same heap, projection keeps
-- the exact return value and finds a position for every represented exit.
theorem restrict_exact (f : Window σ) (call : σ → Option (α × σ)) (i : Fin (f.count+1)) :
    (∃ j, f.restrict call i.succ = some (x,Fin.succ j) ∧ f.evaluate j = h) ↔
    call (f.evaluate i) = some (x,h) ∧ ∃ j, f.evaluate j = h := by
  have live : i.succ ≠ 0 := Fin.succ_ne_zero i
  constructor
  · rintro ⟨j,result,eq⟩
    cases raw : call (f.evaluate i) with
    | none => simp [restrict,heap,live,raw] at result
    | some pair =>
      obtain ⟨y,last⟩ := pair
      cases slot : f.locate last with
      | none => simp [restrict,heap,live,raw,slot] at result
      | some k =>
        simp [restrict,heap,live,raw,slot] at result
        obtain ⟨rfl,rfl⟩ := result
        exact ⟨by rw [← eq,locate_sound slot],⟨_,eq⟩⟩
  · rintro ⟨raw,j,rfl⟩
    obtain ⟨k,slot⟩ := locate_complete (f:=f) j
    exact ⟨k,by simp [restrict,heap,live,raw,slot],locate_sound slot⟩

theorem restrict_return (f : Window σ) (call : σ → Option (α × σ))
    {i j : f.Index} (ok : f.restrict call i = some (x,j)) : call (f.heap i) = some (x,f.heap j) := by
  by_cases missing : i = 0
  · simp [restrict,missing] at ok
  · cases raw : call (f.heap i) with
    | none => simp [restrict,missing,raw] at ok
    | some pair =>
      obtain ⟨y,h⟩ := pair
      cases slot : f.locate h with
      | none => simp [restrict,missing,raw,slot] at ok
      | some k =>
        simp [restrict,missing,raw,slot] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact congrArg (fun state => some (y,state)) (locate_sound slot).symm

private def state (f : Window σ) (st : Nat × f.Index × Table Key) : Nat × σ × Table Key :=
  (st.1,f.heap st.2.1,st.2.2)

private def callback (f : Window σ) (call : Nat × σ × Table Key → Option (α × (Nat × σ × Table Key)))
    (st : Nat × f.Index × Table Key) : Option (α × (Nat × f.Index × Table Key)) := do
  if st.2.1 = 0 then none else
    let (x,budget,h,table) ← call (f.state st)
    let j ← f.locate h
    return (x,budget,j.succ,table)

-- The two total Rust primitives cannot use Option to signal a missing heap.
-- An out-of-window result goes to zero. A successful level instantiation can
-- return a positive index only with the actual represented successor.
private def total (f : Window σ) (failed : α) (call : σ → α × σ) (i : f.Index) : α × f.Index :=
  if i = 0 then (failed,0) else
    let (x,h) := call (f.heap i)
    match f.locate h with
    | some j => (x,j.succ)
    | none => (failed,0)

private theorem total_exact (f : Window σ) (failed : α) (call : σ → α × σ) (i : Fin (f.count+1)) :
    (∃ j, f.total failed call i.succ = (x,Fin.succ j) ∧ f.evaluate j = h) ↔
      call (f.evaluate i) = (x,h) ∧ ∃ j, f.evaluate j = h := by
  have live := Fin.succ_ne_zero i
  constructor
  · rintro ⟨j,result,eq⟩
    cases raw : call (f.evaluate i) with | mk y last =>
      cases slot : f.locate last with
      | none =>
        have absurd : (0 : f.Index) = j.succ := by
          simpa [total,heap,live,raw,slot] using congrArg Prod.snd result
        exact False.elim (Fin.succ_ne_zero j absurd.symm)
      | some k =>
        simp [total,heap,live,raw,slot] at result
        obtain ⟨rfl,rfl⟩ := result
        exact ⟨by rw [← eq,locate_sound slot],⟨_,eq⟩⟩
  · rintro ⟨raw,j,rfl⟩
    obtain ⟨k,slot⟩ := locate_complete (f:=f) j
    exact ⟨k,by simp [total,heap,live,raw,slot],locate_sound slot⟩

def operations (f : Window σ) (raw : CheckTranscript.Operations σ) : CheckTranscript.Operations f.Index where
  arena := {
    read := fun k i => raw.arena.read k (f.heap i)
    required := fun k i => raw.arena.required k (f.heap i)
    scope := fun bs => f.total 0 (raw.arena.scope bs)
    instantiate := fun k => f.total (.error 0) (raw.arena.instantiate k)
    shift := fun k d => f.restrict (raw.arena.shift k d)
    insert := fun row => f.restrict (raw.arena.insert row)
    replace := fun b x => f.restrict (raw.arena.replace b x)
    compare := fun bs st l r c => f.callback (fun s => raw.arena.compare bs s l r c) st }
  infer := fun st bs k => f.callback (fun s => raw.infer s bs k) st

theorem insert_exact (f : Window σ) (raw : CheckTranscript.Operations σ) (i : Fin (f.count+1)) :
    (∃ j, (f.operations raw).arena.insert row i.succ = some (k,Fin.succ j) ∧ f.evaluate j = h) ↔
      raw.arena.insert row (f.evaluate i) = some (k,h) ∧ ∃ j, f.evaluate j = h :=
  f.restrict_exact _ _

-- The projected allocator uses the raw rows, bounds and level flag from
-- before this very insertion. One raw law covers every finite invocation.
theorem allocator_law (f : Window σ) (raw : CheckTranscript.Operations σ)
    (physical : AllocatorRun.Law raw.arena limit flag) :
    AllocatorRun.Law (f.operations raw).arena limit (fun s row => flag (f.heap s) row) := by
  intro row s k t ok
  have call : raw.arena.insert row (f.heap s) = some (k,f.heap t) :=
    f.restrict_return (raw.arena.insert row) ok
  have observed := physical call
  exact ⟨observed.vacant,observed.row,observed.required⟩

theorem scope_exact (f : Window σ) (raw : CheckTranscript.Operations σ) (i : Fin (f.count+1)) :
    (∃ j, (f.operations raw).arena.scope bs i.succ = (number,Fin.succ j) ∧ f.evaluate j = h) ↔
      raw.arena.scope bs (f.evaluate i) = (number,h) ∧ ∃ j, f.evaluate j = h :=
  total_exact f _ _ _

theorem instantiate_exact (f : Window σ) (raw : CheckTranscript.Operations σ) (i : Fin (f.count+1)) :
    (∃ j, (f.operations raw).arena.instantiate k i.succ = (result,Fin.succ j) ∧ f.evaluate j = h) ↔
      raw.arena.instantiate k (f.evaluate i) = (result,h) ∧ ∃ j, f.evaluate j = h :=
  total_exact f _ _ _

theorem reads (f : Window σ) (raw : CheckTranscript.Operations σ) (i : Fin (f.count+1)) (k : Key) :
    (f.operations raw).arena.read k i.succ = raw.arena.read k (f.evaluate i) ∧
    (f.operations raw).arena.required k i.succ = raw.arena.required k (f.evaluate i) := ⟨rfl,rfl⟩

theorem outside (f : Window σ) (raw : CheckTranscript.Operations σ) (bs : List Key) (b x k : Key)
    (row : TermRow Key) (distance budget : Nat) (table : Table Key) :
    let p := f.operations raw
    p.arena.scope bs 0 = (0,0) ∧ p.arena.instantiate b 0 = (.error 0,0) ∧
    p.arena.shift b distance 0 = none ∧ p.arena.insert row 0 = none ∧ p.arena.replace b x 0 = none ∧
    p.arena.compare bs (budget,0,table) b x k = none ∧ p.infer (budget,0,table) bs k = none := by
  simp [operations,total,restrict,callback]

def record (f : Window σ) (r : CheckTranscript.Record f.Index) : CheckTranscript.Record σ :=
  ⟨f.state r.initial,r.bindings,r.term,r.returned,f.state r.final⟩

-- Positions one and two both name heap 7. The return goes to the position
-- for heap 11; a return to heap 12 cannot produce a live successor.
theorem duplicate_and_absent :
    let f : Window Nat := ⟨2,fun i => if i.val < 2 then 7 else 11,inferInstance⟩
    let advance := fun (h : Nat) => some (42,h+4)
    f.restrict advance 1 = some (42,3) ∧ f.restrict advance 2 = some (42,3) ∧
    f.restrict advance 3 = none ∧ f.restrict (fun _ => some (42,12)) 1 = none ∧
    f.total 0 (fun _ => (42,12)) 1 = (0,0) ∧ f.total 0 (fun _ => (42,11)) 2 = (42,3) := by
  decide

end Window

structure Invocation (src : Source σ) (pre : List DeclarationEntry) (w goal : Key) extends Window σ where
  entry : Fin (count+1)
  budget : Nat

def Invocation.raw {src : Source σ} (i : Invocation src pre w goal) : CheckTranscript.Operations σ :=
  src.operations pre w goal (i.budget,i.evaluate i.entry)

def Invocation.ops {src : Source σ} (i : Invocation src pre w goal) : CheckTranscript.Operations i.toWindow.Index := i.toWindow.operations i.raw

theorem Invocation.allocator_law {src : Source σ} (i : Invocation src pre w goal)
    (physical : AllocatorRun.Law src.arena limit flag) :
    AllocatorRun.Law i.ops.arena limit (fun s row => flag (i.toWindow.heap s) row) := by
  apply i.toWindow.allocator_law i.raw
  intro row s k t call
  have observed := physical (row:=row) (s:=s) (k:=k) (t:=t) call
  exact ⟨observed.vacant,observed.row,observed.required⟩

-- Each check owns its finite set of primitive states. Evaluating the entry
-- and exit identifies the caller's actual heaps; the check also returns the
-- exact remaining budget. Distinct local states may share an arena cursor.
structure Return (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (src : Source σ) (body : Body σ) (w goal : Key) (start finish : State σ)
    extends Invocation src pre w goal where
  exit : Fin (count+1)
  remaining : Nat
  input : start = some (budget,evaluate entry)
  output : finish = some (remaining,evaluate exit)
  actual : body pre 0 w goal start = (true,finish)
  capture : CheckTranscript.Capture read v pre ds toInvocation.ops w goal
  forest : CallAlignment.Calls
  parsed : CallNesting.callForest (fun _ => none) capture.journal = some forest
  table : Table Key
  restored : List Key
  records : List (CheckTranscript.Record toInvocation.toWindow.Index)
  logged : CheckCallLog.check (CheckFormedEffects.ops read pre v ds toInvocation.ops.core toInvocation.ops.infer)
    (ids.idxOf w + 1) [] w goal (budget,entry.succ,fun _ => none) =
      some (.checked restored,(remaining,exit.succ,table),records)
  liveRecords : ∀ r ∈ records, r.initial.2.1 ≠ 0 ∧ r.final.2.1 ≠ 0
  rawLogged : CheckCallLog.check (CheckFormedEffects.ops read pre v ds toInvocation.raw.core toInvocation.raw.infer)
    (ids.idxOf w + 1) [] w goal (budget,evaluate entry,fun _ => none) =
      some (.checked restored,(remaining,evaluate exit,table),records.map toInvocation.toWindow.record)
  supported : CheckTranscript.Supported capture forest records

variable {read : Reader} {src : Source σ} {body : Body σ}

theorem Return.checked {v : View ids} (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (r : Return read v pre ds src body w goal start finish) : CheckedHandles read (signature (v.graph ds)) w goal := by
  let sess := CheckTranscript.session r.toInvocation.ops r.capture.journal r.forest
  have again := CheckCallLog.replay_check r.logged (CheckSession.operations read pre v ds sess).infer
    (fun _ mem => r.supported.replay mem)
  exact (CheckSession.checked live packed (r.capture.evidence live packed r.forest)
    CheckFormedSound.Bound.empty PhysicalHistory.empty again).1

-- A changed returned budget or evaluated heap contradicts the very same
-- successful callback, even when two local states evaluate to one raw heap.
theorem Return.unique_output {v : View ids} (r : Return read v pre ds src body w goal start finish)
    (observed : body pre 0 w goal start = (true,some (left,after))) :
    left = r.remaining ∧ after = r.evaluate r.exit := by
  have eq := Option.some.inj ((congrArg Prod.snd (observed.symm.trans r.actual)).trans r.output)
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

-- Match another reading of the completed inner journal to the public return.
-- A substituted exit heap or remaining budget cannot pass both observations.
theorem Return.recorded_output {v : View ids} (r : Return read v pre ds src body w goal start finish)
    {remaining : Nat} {exit : Fin (r.count+1)} {table : Table Key}
    {records : List (CheckTranscript.Record r.toInvocation.toWindow.Index)}
    (physical : body pre 0 w goal start = (true,some (left,heap)))
    (logged : CheckCallLog.check (CheckFormedEffects.ops read pre v ds r.toInvocation.ops.core r.toInvocation.ops.infer)
      (ids.idxOf w + 1) [] w goal (r.budget,r.entry.succ,fun _ => none) =
        some (.checked ys,(remaining,exit.succ,table),records)) :
    left = remaining ∧ heap = r.evaluate exit := by
  have eq := Option.some.inj (r.logged.symm.trans logged)
  have budgetEq := congrArg (fun x => x.2.1.1) eq
  have exitEq := congrArg (fun x => x.2.1.2.1) eq
  obtain ⟨leftEq,heapEq⟩ := r.unique_output physical
  exact ⟨leftEq.trans budgetEq,heapEq.trans (congrArg r.evaluate (Fin.succ_inj.mp exitEq))⟩

-- The external callback and the raw operations used for this invocation both
-- returned checked with the same remaining budget and the same physical heap.
theorem Return.raw_output {v : View ids} (r : Return read v pre ds src body w goal start finish) :
    body pre 0 w goal start = (true,some (r.remaining,r.evaluate r.exit)) ∧
    CheckFormed.run (CheckFormedEffects.ops read pre v ds r.toInvocation.raw.core r.toInvocation.raw.infer)
      (ids.idxOf w + 1) [] w goal (r.budget,r.evaluate r.entry,fun _ => none) =
      some (.checked r.restored,r.remaining,r.evaluate r.exit,r.table) :=
  ⟨r.output ▸ r.actual,CheckCallLog.erase_check r.rawLogged⟩

structure Entry (σ : Type) where
  pre : List DeclarationEntry
  arity : Nat
  witness : Key
  goal : Key
  start : State σ
  finish : State σ

private def observeRow (op : SignatureLoop.Operations (State σ)) (pre : List DeclarationEntry)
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
      Nonempty (Return read v q.pre rows src body q.witness q.goal q.start q.finish))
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
    (src : Source σ) (sortCalls : SignatureInvocations.Calls σ) (checkBody : Body σ)
    (prim : HeadMachine.PrimitiveReads read src.arena.heads)
    (entries : SignatureInvocations.InferenceEvidence read v (src.sortCalls sortCalls))
    (signatureRun : SignatureLoop.checkSignature (signatureOp read ids src sortCalls checkBody) actual start =
      some (.accepted actual middle))
    (signatureBodies : ∀ q ∈ calls (signatureOp read ids src sortCalls checkBody) [] actual start,
      q.arity = 0 → ∀ {rows}, projectDeclarations v q.pre = some rows →
      Nonempty (Return read v q.pre rows src checkBody q.witness q.goal q.start q.finish))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (root : Return read v actual ds src checkBody ids[h.val] ids[e.val] middle finish)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat)
    (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  let op := signatureOp read ids src sortCalls checkBody
  let rootEntry : Entry σ := ⟨actual,0,ids[h.val],ids[e.val],middle,finish⟩
  let allow := rootEntry :: calls op [] actual start
  have rootMem : rootEntry ∈ allow := List.mem_cons_self
  have replay := signature_replayed op allow [] actual signatureRun
    (fun q mem => List.mem_cons_of_mem _ mem)
  apply CheckSession.authorized_calls live decls src.arena.heads (src.sortCalls sortCalls) prim entries (restricted checkBody allow)
    (restricted_checked (src:=src) live allow checkBody ?_) replay h e T requested
    (included checkBody allow rootMem root.actual) walk grants policy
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
#print axioms Return.raw_output
#print axioms Return.checked
#print axioms Return.unique_output
#print axioms Return.recorded_output
#print axioms authorized_external
end Omega.Strengthening.Runtime.PhysicalCheckReturn
