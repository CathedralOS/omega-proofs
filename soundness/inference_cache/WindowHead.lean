import PhysicalCheckWindow
import HeadProjection

namespace Omega.Strengthening.Runtime.PhysicalCheckReturn.Window
open ArenaGrants StoredGraph RecursiveInference Omega.DriverFlow.Handles

private def withTable (f : Window σ) (st : f.Index × Table Key) : σ × Table Key :=
  (f.heap st.1,st.2)

private def Represents (f : Window σ) (localState : f.Index × Table Key) (rawState : σ × Table Key) : Prop :=
  localState.1 ≠ 0 ∧ rawState = withTable f localState

-- Substitution and neutral application rebuilding only change the arena. Lift
-- the successful raw return while keeping every entry in the original table.
private theorem partialCall (f : Window σ) (op : σ → Option (Key × σ))
    {i j : f.Index} {table nextTable : Table Key}
    (ok : (f.restrict op i).map (fun (x,s) => (x,s,table)) = some (k,j,nextTable)) :
    ∃ after, (op (f.heap i)).map (fun (x,s) => (x,s,table)) = some (k,after) ∧
      Represents f (j,nextTable) after := by
  obtain ⟨⟨out,atIndex⟩,selected,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨live,actual⟩ := f.restrict_live op selected
  exact ⟨_,by rw [actual]; rfl,live,rfl⟩

private theorem heads (f : Window σ) (raw : CheckTranscript.Operations σ) :
    HeadProjection.Primitives (Represents f) (f.operations raw).core.heads raw.core.heads where
  instantiateEmpty := by
    rintro b ⟨i,table⟩ _ k ⟨j,t⟩ ⟨_,rfl⟩ got
    let a := (f.operations raw).arena
    have answer : a.heads.instantiateEmpty b i = (some k,j) :=
      congrArg (fun pair => (pair.1,pair.2.1)) got
    have kept : table = t := congrArg (fun pair => pair.2.2) got
    subst t
    have localCall := a.empty_result answer
    obtain ⟨live,actual⟩ := f.total_return_live (Except.error 0) (raw.arena.instantiate b)
      localCall (by intro h; cases h)
    refine ⟨(f.heap j,table),?_,live,rfl⟩
    change (((raw.arena.instantiate b (f.heap i)).1.toOption,(raw.arena.instantiate b (f.heap i)).2,table)) = _
    rw [actual]
    rfl
  substitute := by
    rintro b x ⟨i,t⟩ _ k ⟨j,u⟩ ⟨_,rfl⟩ got
    exact partialCall f (raw.arena.replace b x) got
  insertApply := by
    rintro fn x ⟨i,t⟩ _ k ⟨j,u⟩ ⟨_,rfl⟩ got
    exact partialCall f (raw.arena.insert (.apply fn x)) got

-- The evaluator follows the same focus, pending parents, and contraction
-- budget through both heaps. The returned local index names the raw heap.
theorem head_return (f : Window σ) (raw : CheckTranscript.Operations σ)
    {ids : List Key} {read : Reader} {pre : List DeclarationEntry} {st last : Nat × f.Index × Table Key}
    (live : st.2.1 ≠ 0)
    (ran : CheckFormedEffects.head ids read pre (f.operations raw).core.heads st h = some (k,last)) :
    last.2.1 ≠ 0 ∧ CheckFormedEffects.head ids read pre raw.core.heads (f.state st) h =
      some (k,f.state last) := by
  obtain ⟨budget,i,t⟩ := st
  obtain ⟨left,j,u⟩ := last
  have start : Represents f (i,t) (withTable f (i,t)) := ⟨live,rfl⟩
  change HeadMachine.normalizeFinite ids read pre (f.operations raw).core.heads h budget (i,t) =
    some (k,left,j,u) at ran
  obtain ⟨after,actual,positive,same⟩ := HeadProjection.normalizeFinite (R:=Represents f)
    (localOps:=(f.operations raw).core.heads) (rawOps:=raw.core.heads) (heads f raw) start ran
  subst after
  exact ⟨positive,actual⟩

theorem sort_return (f : Window σ) (raw : CheckTranscript.Operations σ)
    {ids : List Key} {read : Reader} {pre : List DeclarationEntry} {st last : Nat × f.Index × Table Key}
    (live : st.2.1 ≠ 0)
    (ran : CheckFormedEffects.sort ids read pre (f.operations raw).core.heads st h = some (l,last)) :
    last.2.1 ≠ 0 ∧ CheckFormedEffects.sort ids read pre raw.core.heads (f.state st) h =
      some (l,f.state last) := by
  unfold CheckFormedEffects.sort at ran ⊢
  obtain ⟨⟨out,mid⟩,normalized,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨level,found,endEq⟩ := Option.bind_eq_some_iff.mp rest
  cases endEq
  obtain ⟨positive,actual⟩ := f.head_return raw live normalized
  exact ⟨positive,by simp [actual,found]⟩

#print axioms head_return
#print axioms sort_return
end Omega.Strengthening.Runtime.PhysicalCheckReturn.Window
