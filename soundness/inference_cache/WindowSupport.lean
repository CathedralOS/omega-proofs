import PhysicalCheckWindow
import HeadSupport
import CheckSupport

namespace Omega.Strengthening.Runtime.PhysicalCheckReturn.Window
open ArenaGrants StoredGraph RecursiveInference Omega.DriverFlow.Handles Omega.DriverFlow

def Covers (f : Window σ) (heaps : List σ) : Prop :=
  ∀ h ∈ heaps, ∃ i, f.evaluate i = h

def RepresentsState (f : Window σ) (raw : Nat × σ × Table Key)
    (loc : Nat × f.Index × Table Key) : Prop :=
  loc.2.1 ≠ 0 ∧ f.state loc = raw

private def RepresentsHeap (f : Window σ) (raw : σ × Table Key) (loc : f.Index × Table Key) : Prop :=
  loc.1 ≠ 0 ∧ (f.heap loc.1,loc.2) = raw

private theorem locate_covered {f : Window σ} {h : σ} (inside : ∃ i, f.evaluate i = h) :
    ∃ j, f.locate h = some j ∧ f.evaluate j = h := by
  obtain ⟨i,rfl⟩ := inside
  obtain ⟨j,hit⟩ := f.locate_complete i
  exact ⟨j,hit,locate_sound hit⟩

-- The inference and comparison callbacks return an arena alongside their
-- own budget and table. Only the returned arena needs a place in the window.
private theorem callback_lift {f : Window σ} {call : Nat × σ × Table Key → Option (α × (Nat × σ × Table Key))}
    {s next : Nat × σ × Table Key} {st : Nat × f.Index × Table Key} (done : call s = some (x,next))
    (covered : ∃ i, f.evaluate i = next.2.1) (rel : RepresentsState f s st) :
    ∃ last, f.callback call st = some (x,last) ∧ RepresentsState f next last := by
  obtain ⟨budget,h,t⟩ := next
  obtain ⟨yes,source⟩ := rel
  obtain ⟨j,hit,same⟩ := locate_covered covered
  refine ⟨(budget,j.succ,t),?_,Fin.succ_ne_zero _,?_⟩
  · simp [callback,yes,source,done,hit]
  · change (budget,f.evaluate j,t) = _
    rw [same]

private theorem restricted_lift (f : Window σ) (call : σ → Option (Key × σ)) {s next : σ × Table Key}
    {st : f.Index × Table Key} (inside : ∃ i, f.evaluate i = next.1) (rel : RepresentsHeap f s st)
    (done : (call s.1).map (fun (k,h) => (k,h,s.2)) = some (k,next)) :
    ∃ after, (f.restrict call st.1).map (fun (k,h) => (k,h,st.2)) = some (k,after) ∧
      RepresentsHeap f next after := by
  obtain ⟨live,rfl⟩ := rel
  obtain ⟨⟨key,h⟩,actual,eq⟩ := Option.map_eq_some_iff.mp done
  cases eq
  obtain ⟨j,hit,same⟩ := locate_covered inside
  refine ⟨(j.succ,st.2),?_,Fin.succ_ne_zero _,?_⟩
  · simp [restrict,live,actual,hit]
  · change (f.evaluate j,st.2) = _
    rw [same]

private theorem instantiate_lift (f : Window σ) (raw : CheckTranscript.Operations σ) {s next : σ × Table Key}
    {st : f.Index × Table Key} (inside : ∃ i, f.evaluate i = next.1) (rel : RepresentsHeap f s st)
    (done : raw.core.heads.instantiateEmpty b s = (some k,next)) :
    ∃ after, (f.operations raw).core.heads.instantiateEmpty b st = (some k,after) ∧
      RepresentsHeap f next after := by
  obtain ⟨live,rfl⟩ := rel
  obtain ⟨heap,t⟩ := next
  have empty : raw.arena.heads.instantiateEmpty b (f.heap st.1) = (some k,heap) :=
    congrArg (fun pair => (pair.1,pair.2.1)) done
  have kept : st.2 = t := congrArg (fun pair => pair.2.2) done
  subst t
  obtain ⟨j,hit,same⟩ := locate_covered inside
  have success : (f.operations raw).arena.instantiate b st.1 = (.ok k,j.succ) := by
    change f.total _ (raw.arena.instantiate b) st.1 = _
    have actual : raw.arena.instantiate b (f.heap st.1) = (.ok k,heap) := raw.arena.empty_result empty
    change f.locate heap = some j at hit
    simp [total,live,actual,hit]
  refine ⟨(j.succ,st.2),?_,Fin.succ_ne_zero _,?_⟩
  · change (((f.operations raw).arena.instantiate b st.1).1.toOption,
      ((f.operations raw).arena.instantiate b st.1).2,st.2) = _
    rw [success]
    rfl
  · change (f.evaluate j,st.2) = _
    rw [same]

private theorem heads_on (f : Window σ) (raw : CheckTranscript.Operations σ) (states : List (σ × Table Key))
    (covered : f.Covers (states.map Prod.fst)) :
    HeadSupport.PrimitivesOn states (RepresentsHeap f) raw.core.heads (f.operations raw).core.heads where
  instantiateEmpty := by
    intro b s t k next _ member rel done
    exact instantiate_lift f raw (covered _ (List.mem_map_of_mem member)) rel done
  substitute := by
    intro b x s t k next _ member rel done
    exact restricted_lift f (raw.arena.replace b x) (covered _ (List.mem_map_of_mem member)) rel done
  insertApply := by
    intro a x s t k next _ member rel done
    exact restricted_lift f (raw.arena.insert (.apply a x)) (covered _ (List.mem_map_of_mem member)) rel done

private theorem head_support (raw : CheckTranscript.Operations σ)
    {ids : List Key} {read : Reader} {pre : List DeclarationEntry} {st last : Nat × σ × Table Key}
    (done : CheckFormedEffects.head ids read pre raw.core.heads st h = some (k,last)) :
    ∃ heaps : List σ, ∀ (f : Window σ), f.Covers heaps →
      ∀ {start}, f.RepresentsState st start →
      ∃ finish, CheckFormedEffects.head ids read pre (f.operations raw).core.heads start h = some (k,finish) ∧
        f.RepresentsState last finish := by
  obtain ⟨budget,s,t⟩ := st
  obtain ⟨left,final,u⟩ := last
  let states := HeadSupport.finiteStates ids read pre raw.core.heads h budget (s,t)
  refine ⟨states.map Prod.fst,?_⟩
  rintro f cover ⟨b,i,table⟩ ⟨live,same⟩
  change (b,f.heap i,table) = (budget,s,t) at same
  cases same
  change HeadMachine.normalizeFinite ids read pre raw.core.heads h budget (f.heap i,t) =
    some (k,left,final,u) at done
  have before : RepresentsHeap f (f.heap i,t) (i,t) := ⟨live,rfl⟩
  obtain ⟨⟨j,after⟩,replayed,positive,equal⟩ :=
    HeadSupport.normalizeFinite_on (heads_on f raw _ cover) before done
  exact ⟨(left,j,after),replayed,positive,congrArg (fun heap => (left,heap)) equal⟩

private theorem sort_support (raw : CheckTranscript.Operations σ)
    {ids : List Key} {read : Reader} {pre : List DeclarationEntry} {st last : Nat × σ × Table Key}
    (done : CheckFormedEffects.sort ids read pre raw.core.heads st h = some (l,last)) :
    ∃ heaps : List σ, ∀ (f : Window σ), f.Covers heaps →
      ∀ {start}, f.RepresentsState st start →
      ∃ finish, CheckFormedEffects.sort ids read pre (f.operations raw).core.heads start h = some (l,finish) ∧
        f.RepresentsState last finish := by
  unfold CheckFormedEffects.sort at done
  obtain ⟨⟨head,after⟩,ran,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨level,found,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  obtain ⟨heaps,sim⟩ := head_support raw ran
  refine ⟨heaps,?_⟩
  intro f cover start before
  obtain ⟨finish,replayed,rel⟩ := sim f cover before
  exact ⟨finish,by simp [CheckFormedEffects.sort,replayed,found],rel⟩

private theorem insert_lift (f : Window σ) (raw : CheckTranscript.Operations σ)
    {st last : Nat × σ × Table Key} {start : Nat × f.Index × Table Key}
    (cover : ∃ j, f.evaluate j = last.2.1) (before : f.RepresentsState st start)
    (done : CheckFormedEffects.insertSort raw.core.leaves st l = some (k,last)) :
    ∃ finish, CheckFormedEffects.insertSort (f.operations raw).core.leaves start l = some (k,finish) ∧
      f.RepresentsState last finish := by
  obtain ⟨b,i,t⟩ := start
  obtain ⟨live,rfl⟩ := before
  change ((raw.arena.insert (.sort l) (f.heap i)).map (fun (key,h) => (key,h,t))).map
    (fun (key,heap) => (key,b,heap)) = some (k,last) at done
  obtain ⟨⟨k',h,u⟩,allocated,eq⟩ := Option.map_eq_some_iff.mp done
  cases eq
  obtain ⟨after,replayed,positive,same⟩ :=
    restricted_lift f (raw.arena.insert (.sort l)) cover (show RepresentsHeap f (f.heap i,t) (i,t) from ⟨live,rfl⟩) allocated
  refine ⟨(b,after),?_,positive,congrArg (fun heap => (b,heap)) same⟩
  change (((f.restrict (raw.arena.insert (.sort l)) i).map (fun (key,h) => (key,h,t))).map
    (fun (key,heap) => (key,b,heap))) = _
  rw [replayed]
  rfl

-- Pure row and structural reads use the same physical reader and declared
-- graph in every window, independent of the currently selected heap.
theorem check_readers (f : Window σ) (raw : CheckTranscript.Operations σ) (read : Reader)
    (pre : List DeclarationEntry) (v : View ids) (ds : List (DeclRow (Fin ids.length))) :
    CheckSupport.Readers (CheckFormedEffects.ops read pre v ds raw.core raw.infer)
      (CheckFormedEffects.ops read pre v ds (f.operations raw).core (f.operations raw).infer)
      f.RepresentsState := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

-- An infer/compare callback or allocator write needs its returned heap.
-- A head or sort call includes the intermediate heaps that its evaluator visits.
theorem call_support (raw : CheckTranscript.Operations σ) {read : Reader} {pre : List DeclarationEntry}
    {v : View ids} {ds : List (DeclRow (Fin ids.length))}
    {c : CheckSupport.Call (Nat × σ × Table Key) Key Nat}
    (done : c.Ran (CheckFormedEffects.ops read pre v ds raw.core raw.infer)) :
    ∃ heaps : List σ, ∀ f : Window σ, f.Covers heaps →
      c.Replays (CheckFormedEffects.ops read pre v ds (f.operations raw).core (f.operations raw).infer) f.RepresentsState := by
  obtain ⟨s,action,k,last⟩ := c
  cases action with
  | infer bs h =>
    refine ⟨[last.2.1],?_⟩
    intro f cover st rel
    exact callback_lift (call:=fun r => raw.infer r bs h) done (cover _ (by simp)) rel
  | compare bs a d c =>
    refine ⟨[last.2.1],?_⟩
    intro f cover st rel
    exact callback_lift (call:=fun r => raw.arena.compare bs r a d c) done (cover _ (by simp)) rel
  | insert l =>
    refine ⟨[last.2.1],?_⟩
    intro f cover st rel
    exact insert_lift f raw (cover _ (by simp)) rel done
  | head bs h =>
    obtain ⟨heaps,lift⟩ := head_support raw (ids:=ids) (read:=read) (pre:=pre) (h:=h) done
    exact ⟨heaps,fun f cover _ rel => lift f cover rel⟩
  | sort bs h ty =>
    obtain ⟨heaps,lift⟩ := sort_support raw (ids:=ids) (read:=read) (pre:=pre) (h:=ty) done
    exact ⟨heaps,fun f cover _ rel => lift f cover rel⟩

#print axioms check_readers
#print axioms call_support

namespace Example

private def key (slot : Nat) : Key := ⟨slot,1⟩
private def ids := [key 1,key 2,key 3]
private def pre : List DeclarationEntry := [⟨true,0,key 1,some (key 2)⟩,⟨true,0,key 1,some (key 1)⟩]
private def read (h : Key) : Option (TermRow Key) :=
  if h = key 3 then some (.constant 0)
  else if h = key 2 then some (.constant 1)
  else if h = key 1 then some (.sort 0)
  else none

-- Unfolding each of two declarations advances the fixture's heap counter.
-- Its value distinguishes the intermediate heap from both endpoints.
private def raw : CheckTranscript.Operations Nat :=
  ⟨{ required := fun _ _ => none, scope := fun _ s => (0,s), read := fun h _ => read h,
     shift := fun _ _ _ => none, instantiate := fun h s => (.ok h,s+1), insert := fun _ _ => none,
     replace := fun _ _ _ => none, compare := fun _ _ _ _ _ => none }, fun _ _ _ => none⟩

private def endpoints : Window Nat := ⟨1,fun i => 2*i.val,inferInstance⟩
private def complete : Window Nat := ⟨2,Fin.val,inferInstance⟩
private def runHead (p : CheckTranscript.Operations σ) (entry : σ) :=
  CheckFormedEffects.head ids read pre p.core.heads (2,entry,fun _ => none) (key 3)

theorem intermediate :
    runHead raw 0 = some (key 1,0,2,fun _ => none) ∧
    runHead (endpoints.operations raw) 1 = none ∧
    runHead (complete.operations raw) 1 = some (key 1,0,3,fun _ => none) := ⟨rfl,rfl,rfl⟩

#print axioms intermediate
end Example

end Omega.Strengthening.Runtime.PhysicalCheckReturn.Window
