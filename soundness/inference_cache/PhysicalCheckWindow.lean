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

def state (f : Window σ) (st : Nat × f.Index × Table Key) : Nat × σ × Table Key :=
  (st.1,f.heap st.2.1,st.2.2)

def callback (f : Window σ) (call : Nat × σ × Table Key → Option (α × (Nat × σ × Table Key)))
    (st : Nat × f.Index × Table Key) : Option (α × (Nat × f.Index × Table Key)) := do
  if st.2.1 = 0 then none else
    let (x,budget,h,table) ← call (f.state st)
    let j ← f.locate h
    return (x,budget,j.succ,table)

-- The two total Rust primitives cannot use Option to signal a missing heap.
-- An out-of-window result goes to zero. A successful level instantiation can
-- return a positive index only with the actual represented successor.
def total (f : Window σ) (failed : α) (call : σ → α × σ) (i : f.Index) : α × f.Index :=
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

-- A total primitive uses its failure value for a missing result. Any
-- distinct result identifies both a live successor and its raw heap.
theorem total_return_live (f : Window σ) (failed : α) (call : σ → α × σ)
    {i j : f.Index} (ok : f.total failed call i = (x,j)) (success : x ≠ failed) :
    j ≠ 0 ∧ call (f.heap i) = (x,f.heap j) := by
  by_cases missing : i = 0
  · simp [total,missing] at ok
    exact False.elim (success ok.1.symm)
  · cases raw : call (f.heap i) with | mk y h =>
      cases slot : f.locate h with
      | none =>
        simp [total,missing,raw,slot] at ok
        exact False.elim (success ok.1.symm)
      | some k =>
        simp [total,missing,raw,slot] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact ⟨Fin.succ_ne_zero k,by simp [heap,locate_sound slot]⟩

-- Successful partial calls retain a represented result even when the same
-- raw heap occurs at several positions in the window.
theorem restrict_live (f : Window σ) (call : σ → Option (α × σ)) {i j : f.Index}
    (ok : f.restrict call i = some (x,j)) : j ≠ 0 ∧ call (f.heap i) = some (x,f.heap j) := by
  refine ⟨?_, f.restrict_return call ok⟩
  unfold restrict at ok
  split at ok
  · contradiction
  · obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨k,_,result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    exact Fin.succ_ne_zero k

theorem callback_return_live (f : Window σ)
    (call : Nat × σ × Table Key → Option (α × (Nat × σ × Table Key)))
    {st last : Nat × f.Index × Table Key} (ok : f.callback call st = some (x,last)) :
    last.2.1 ≠ 0 ∧ call (f.state st) = some (x,f.state last) := by
  unfold callback at ok
  split at ok
  · contradiction
  · obtain ⟨⟨y,b,h,t⟩,raw,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨k,slot,equal⟩ := Option.bind_eq_some_iff.mp rest
    cases equal
    exact ⟨Fin.succ_ne_zero k,by simpa [state,heap,locate_sound slot] using raw⟩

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

theorem insertSort_return (f : Window σ) (raw : CheckTranscript.Operations σ)
    {st last : Nat × f.Index × Table Key}
    (ok : CheckFormedEffects.insertSort (f.operations raw).core.leaves st l = some (k,last)) :
    last.2.1 ≠ 0 ∧ CheckFormedEffects.insertSort raw.core.leaves (f.state st) l = some (k,f.state last) := by
  rcases st with ⟨b,i,t⟩
  change (Option.map _ (Option.map _ (f.restrict (raw.arena.insert (.sort l)) i))) = _ at ok
  cases hit : f.restrict (raw.arena.insert (.sort l)) i with
  | none => rw [hit] at ok; contradiction
  | some pair =>
    obtain ⟨v,j⟩ := pair
    rw [hit] at ok
    cases ok
    obtain ⟨live,rawCall⟩ := f.restrict_live _ hit
    refine ⟨live,?_⟩
    change (Option.map _ (Option.map _ (raw.arena.insert (.sort l) (f.heap i)))) = _
    rw [rawCall]
    rfl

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

end Omega.Strengthening.Runtime.PhysicalCheckReturn
