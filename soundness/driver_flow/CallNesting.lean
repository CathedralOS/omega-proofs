import CallTrace

namespace Omega.DriverFlow.RootCheck.CallNesting
open Omega.DriverFlow.Handles CallTrace

-- Each constructor records the first completed call and its following siblings.
-- A miss owns all lookups between its entry and its matching store.
inductive Forest (B C H : Type)
  | nil
  | hit (opening : Opening B C H) (value : H) (rest : Forest B C H)
  | miss (returned : Returned B C H) (children rest : Forest B C H)

def Forest.events : Forest B C H → List (Event B C H)
  | .nil => []
  | .hit o h rest => .hit o.bindings o.request h :: rest.events
  | .miss r children rest =>
      .miss r.bindings r.request :: (children.events ++ .store r.request r.child :: rest.events)

def Forest.returns : Forest B C H → List (Returned B C H)
  | .nil => []
  | .hit _ _ rest => rest.returns
  | .miss r children rest => children.returns ++ r :: rest.returns

def Forest.height : Forest B C H → Nat
  | .nil => 0
  | .hit _ _ rest => max 1 rest.height
  | .miss _ children rest => max (children.height + 1) rest.height

-- Local subtree heights in lookup order, including the one-step cache hits.
def Forest.heights : Forest B C H → List Nat
  | .nil => []
  | .hit _ _ rest => 1 :: rest.heights
  | .miss _ children rest => (children.height+1) :: (children.heights ++ rest.heights)

inductive Valid {B C H : Type} [DecidableEq H] : Forest B C H → Table H → Table H → Prop where
  | nil : Valid .nil m m
  | hit : m q.key = some h → Valid rest m final →
      Valid (.hit ⟨xs,q,m⟩ h rest) m final
  | miss : m q.key = none → Valid children m before → Valid rest (put before q.key h) final →
      Valid (.miss ⟨⟨xs,q,m⟩,h,before⟩ children rest) m final

private abbrev Closing (B C H : Type) := Returned B C H × Forest B C H

-- A store ends the current list of children. The suspended opening supplies
-- its caller and input table, and the current table supplies its pre-store state.
private def decode [DecidableEq H] (stack : List (Opening B C H)) (m : Table H) :
    List (Event B C H) → Option (Forest B C H × List (Closing B C H))
  | [] => if stack.isEmpty then some (.nil,[]) else none
  | .hit xs q h :: tail => do
    guard (m q.key = some h)
    let (rest,pending) ← decode stack m tail
    return (.hit ⟨xs,q,m⟩ h rest,pending)
  | .miss xs q :: tail => do
    guard (m q.key = none)
    let (children,(r,rest)::pending) ← decode (⟨xs,q,m⟩::stack) m tail | none
    return (.miss r children rest,pending)
  | .store q h :: tail => do
    let o::older := stack | none
    guard (o.request.key = q.key)
    let (rest,pending) ← decode older (put m q.key h) tail
    return (.nil,(⟨o,h,m⟩,rest)::pending)

-- The key checks need no decidable equality on binder contexts. For compiled
-- events, from_execution also proves exact equality of the full stored request
-- with its opening, including the context, by re-emitting the input stream.
def callForest [DecidableEq H] (initial : Table H) (events : List (Event B C H)) : Option (Forest B C H) := do
  let (forest,[]) ← decode [] initial events | none
  return forest

private inductive Tail {B C H : Type} [DecidableEq H] :
    List (Opening B C H) → Table H → List (Closing B C H) → Table H → Prop where
  | nil : Tail [] m [] m
  | cons : Valid rest (put before o.request.key h) after → Tail older after pending final →
      Tail (o::older) before ((⟨o,h,before⟩,rest)::pending) final

private def laterEvents : List (Closing B C H) → List (Event B C H)
  | [] => []
  | (r,rest)::next => .store r.request r.child :: (rest.events ++ laterEvents next)

private def laterReturns : List (Closing B C H) → List (Returned B C H)
  | [] => []
  | (r,rest)::next => r :: (rest.returns ++ laterReturns next)

private theorem decoded [DecidableEq H] {ev : List (Event B C H)} (p : Paired stack m ev final rs) :
    ∃ (f : Forest B C H), ∃ pending before, decode stack m ev = some (f,pending) ∧
      Valid f m before ∧ Tail stack before pending final ∧ ev = f.events ++ laterEvents pending ∧
      rs = f.returns ++ laterReturns pending := by
  induction p with
  | done => exact ⟨.nil,[],_,rfl,.nil,.nil,rfl,rfl⟩
  | @hit m h stack events final rs xs q found _ ih =>
    obtain ⟨f,pending,before,rd,valid,tail,e,r⟩ := ih
    exact ⟨.hit ⟨xs,q,m⟩ h f,pending,before,by simp [decode,guard,found,rd],.hit found valid,tail,by simp [Forest.events,e],r⟩
  | @miss m xs q stack events final rs absent _ ih =>
    obtain ⟨children,pending,before,rd,valid,tail,e,r⟩ := ih
    cases tail with
    | cons siblings older =>
      refine ⟨_,_,_,by simp [decode,guard,absent,rd],.miss (xs:=xs) absent valid siblings,older,?_,?_⟩
      · simp [Forest.events,laterEvents,List.append_assoc] at e ⊢
        exact e
      · simpa [Forest.returns,laterReturns,List.append_assoc] using r
  | store _ ih =>
    obtain ⟨f,pending,after,rd,valid,tail,e,r⟩ := ih
    exact ⟨.nil,_,_,by simp [decode,guard,rd],.nil,.cons valid tail,by simp [Forest.events,laterEvents,e],
      by simp [Forest.returns,laterReturns,r]⟩

theorem from_paired [DecidableEq H] {ev : List (Event B C H)} (p : Paired [] initial ev final rs) :
    ∃ f, callForest initial ev = some f ∧ Valid f initial final ∧ f.events = ev ∧ f.returns = rs := by
  obtain ⟨f,pending,last,rd,valid,tail,e,r⟩ := decoded p
  cases tail
  exact ⟨f,by simp [callForest,rd],valid,by simpa [laterEvents] using e.symm,
    by simpa [laterReturns] using r.symm⟩

theorem from_execution [DecidableEq H] {p : Host B C H}
    (ran : Execution p (.ready script ctx initial) final writes ev) :
    ∃ f, callForest initial ev = some f ∧ Valid f initial final ∧ f.events = ev ∧
      (f.returns.map Returned.write).reverse = writes := by
  obtain ⟨rs,pairs,_,wr⟩ := ready_pairs ran
  obtain ⟨f,rd,valid,e,r⟩ := from_paired pairs
  exact ⟨f,rd,valid,e,r ▸ wr⟩

private def Forest.append (xs ys : Forest B C H) : Forest B C H :=
  match xs with
  | .nil => ys
  | .hit o h rest => .hit o h (rest.append ys)
  | .miss r kids rest => .miss r kids (rest.append ys)

private theorem append_nil (xs : Forest B C H) : xs.append .nil = xs := by
  induction xs <;> simp_all [Forest.append]

private theorem decode_valid [DecidableEq H] {f : Forest B C H} (valid : Valid f m after)
    (suffix : decode stack after leftover = some (following,pending)) :
    decode stack m (f.events ++ leftover) = some (f.append following,pending) := by
  induction valid generalizing stack leftover following pending with
  | nil => exact suffix
  | hit found _ rest => simp [Forest.events,Forest.append,decode,guard,found,rest suffix]
  | @miss m children before rest h final xs q absent kids sibs childrenIH siblingsIH =>
    have later := siblingsIH suffix
    have closed : decode (⟨xs,q,m⟩ :: stack) before (.store q h :: (rest.events ++ leftover)) =
      some (.nil,(⟨⟨xs,q,m⟩,h,before⟩,rest.append following)::pending) := by simp [decode,guard,later]
    have childrenDone := childrenIH closed
    simp [Forest.events,Forest.append,List.append_assoc,decode,guard,absent,childrenDone,append_nil]

theorem readback [DecidableEq H] {f : Forest B C H} (valid : Valid f initial final) :
    callForest initial f.events = some f := by
  have suffix : decode ([] : List (Opening B C H)) final [] = some (.nil,[]) := rfl
  have rd := decode_valid valid suffix
  simp [append_nil] at rd
  simp [callForest,rd]

theorem unique [DecidableEq H] {a b : Forest B C H}
    (first : Valid a initial x) (second : Valid b initial y) (same : a.events = b.events) : a = b := by
  exact Option.some.inj ((readback first).symm.trans (same ▸ readback second))

-- The active Miss stack grows only on a miss. A hit still makes a lookup at
-- the next level and returns immediately, before the next sibling starts.
def levels (openMisses : Nat) : List (Event B C H) → List Nat
  | [] => []
  | .hit .. :: tail => (openMisses+1) :: levels openMisses tail
  | .miss .. :: tail => (openMisses+1) :: levels (openMisses+1) tail
  | .store .. :: tail => levels (openMisses-1) tail

def Forest.depths (f : Forest B C H) (d : Nat) : List Nat :=
  match f with
  | .nil => []
  | .hit _ _ rest => (d+1) :: rest.depths d
  | .miss _ children rest => (d+1) :: (children.depths (d+1) ++ rest.depths d)

private theorem levels_append (f : Forest B C H) (tail : List (Event B C H)) (d : Nat) :
    levels d (f.events ++ tail) = f.depths d ++ levels d tail := by
  induction f generalizing tail d with
  | nil => rfl
  | hit _ _ _ ih => simp [Forest.events,Forest.depths,levels,ih]
  | miss _ _ _ kids rest => simp [Forest.events,Forest.depths,levels,List.append_assoc,kids,rest]

private theorem peak_append (xs ys : List Nat) :
    (xs ++ ys).foldr max 0 = max (xs.foldr max 0) (ys.foldr max 0) := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.max_assoc]

private theorem peak_depths (f : Forest B C H) (d : Nat) :
    max d ((f.depths d).foldr max 0) = d + f.height := by
  induction f generalizing d with
  | nil => simp [Forest.depths,Forest.height]
  | hit _ _ _ ih =>
    have := ih d
    simp only [Forest.height,Forest.depths,List.foldr_cons]
    omega
  | miss _ _ _ kids rest =>
    have := kids (d+1)
    have := rest d
    simp only [Forest.height,Forest.depths,List.foldr_cons,peak_append]
    omega

theorem height_levels (f : Forest B C H) : (levels 0 f.events).foldr max 0 = f.height := by
  have h : levels 0 f.events = f.depths 0 := by simpa [levels] using levels_append f [] 0
  simpa [h] using peak_depths f 0

structure Lookup (B C H : Type) where
  pending : List (Opening B C H)
  opening : Opening B C H
  found : Option H

-- Snapshot the complete open frames and input table at each lookup. The same
-- push and pop as Paired carry sibling stores into the next sample's table.
def lookups [DecidableEq H] (stack : List (Opening B C H)) (m : Table H) :
    List (Event B C H) → List (Lookup B C H)
  | [] => []
  | .hit xs q h :: tail => ⟨stack,⟨xs,q,m⟩,some h⟩ :: lookups stack m tail
  | .miss xs q :: tail => ⟨stack,⟨xs,q,m⟩,none⟩ :: lookups (⟨xs,q,m⟩::stack) m tail
  | .store q h :: tail => lookups stack.tail (put m q.key h) tail

theorem lookup_tables [DecidableEq H] {ev : List (Event B C H)} (paired : Paired stack m ev final rs)
    {sample : Lookup B C H} (seen : sample ∈ lookups stack m ev) :
    sample.opening.initial sample.opening.request.key = sample.found := by
  induction paired with
  | done => cases seen
  | hit ok _ ih | miss ok _ ih =>
    rcases List.mem_cons.mp seen with rfl|later
    · exact ok
    · exact ih later
  | store _ ih => exact ih seen

theorem lookup_levels [DecidableEq H] (stack : List (Opening B C H)) (m : Table H) (ev : List (Event B C H)) :
    (lookups stack m ev).map (fun x => x.pending.length+1) = levels stack.length ev := by
  induction ev generalizing stack m with
  | nil => rfl
  | cons e tail ih =>
    cases e <;> simp [lookups,levels,ih]

theorem execution_height [DecidableEq H] {p : Host B C H}
    (ran : Execution p (.ready script ctx initial) final writes ev) :
    (callForest initial ev).map Forest.height =
      some (((lookups [] initial ev).map (fun x => x.pending.length+1)).foldr max 0) := by
  obtain ⟨f,rd,_,e,_⟩ := from_execution ran
  rw [rd,lookup_levels]
  simp [← e,height_levels]

-- Independently read RememberInference frames from the compiled handle driver's
-- actual continuation stack at each lookup, before it makes its cache decision.
def memoCount : List (Slot C H) → Nat
  | [] => 0
  | .pending _ :: rest => memoCount rest
  | .memo _ :: rest => memoCount rest + 1

private theorem pushed (fs : List Frame) (rest : List (Slot C H)) :
    memoCount (push fs rest) = memoCount rest := by
  unfold push
  induction fs.reverse with
  | nil => rfl
  | cons _ _ ih => exact ih

def actualLevel (s : State C H) : List Nat :=
  match s.point with
  | .infer _ => [memoCount s.stack+1]
  | _ => []

private def outstanding : Control B C H → Nat
  | .ready .. => 0
  | .busy _ _ _ st => memoCount st.stack

private theorem tick_levels [DecidableEq H] {a b : State C H} (xs : List B) (ev : List (Event B C H))
    (s : Handles.Step Compiled.operands Omega.DriverFlow.Compiled.program a b wrote) :
    levels (memoCount a.stack) (event xs a ++ ev) = actualLevel a ++ levels (memoCount b.stack) ev := by
  cases s with
  | hit _ _ _ _ h => simp [event,h,levels,actualLevel]
  | miss _ _ _ _ h _ => simp [event,h,levels,actualLevel,pushed,memoCount]
  | fresh => simp [event,actualLevel,pushed]
  | record => simp [event,actualLevel,memoCount,levels]
  | parent _ _ _ _ ready _ =>
    rename_i oldPoint _ _ _
    cases oldPoint <;> first | contradiction | simp [event,actualLevel,memoCount,pushed]

abbrev Measured [DecidableEq H] (p : Host B C H) :=
  LoggedExec p (([],[]) : List (Event B C H) × List Nat)
    (fun xs st logs => (event xs st ++ logs.1,actualLevel st ++ logs.2))

private theorem measured [DecidableEq H] {p : Host B C H} {s : Control B C H}
    (ran : Execution p s final writes ev) :
    Measured p s final writes (ev,levels (outstanding s) ev) := by
  induction ran with
  | done => exact .done
  | issue _ ih => exact .issue ih
  | deliver x observed _ ih => exact .deliver x observed ih
  | tick step sc _ ih =>
    simp only [outstanding] at ih ⊢
    rw [tick_levels _ _ step]
    exact .tick step sc ih

theorem compiled_levels [DecidableEq H] {p : Host B C H}
    (ran : Execution p (.ready script ctx initial) final writes ev) :
    Measured p (.ready script ctx initial) final writes (ev,levels 0 ev) := measured ran

theorem compiled_forest [DecidableEq H] {p : Host B C H}
    (ran : Execution p (.ready script ctx initial) final writes ev) :
    ∃ f, callForest initial ev = some f ∧ Valid f initial final ∧ f.events = ev ∧
      (f.returns.map Returned.write).reverse = writes ∧
      Measured p (.ready script ctx initial) final writes (ev,levels 0 ev) ∧
      (levels 0 ev).foldr max 0 = f.height := by
  obtain ⟨f,rd,valid,e,w⟩ := from_execution ran
  exact ⟨f,rd,valid,e,w,compiled_levels ran,e ▸ height_levels f⟩

#print axioms from_execution
#print axioms readback
#print axioms unique
#print axioms lookup_tables
#print axioms execution_height
#print axioms compiled_levels
#print axioms compiled_forest

end Omega.DriverFlow.RootCheck.CallNesting
