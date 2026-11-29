import PhysicalCheckReturn
import WindowSupport

namespace Omega.Strengthening.Runtime.PhysicalCheckReturn
open ArenaGrants StoredGraph RecursiveInference
open Omega.DriverFlow Omega.DriverFlow.Handles

private abbrev checkOps (read : Reader) (pre : List DeclarationEntry) (v : View ids)
    (ds : List (DeclRow (Fin ids.length))) (p : CheckTranscript.Operations σ) :=
  CheckFormedEffects.ops read pre v ds p.core p.infer

-- Take the union of the heaps needed by the calls of this execution.
-- A head reduction may have touched heaps absent from both endpoints.
private theorem primitive_heaps (raw : CheckTranscript.Operations σ) {read : Reader}
    {pre : List DeclarationEntry} {v : View ids} {ds : List (DeclRow (Fin ids.length))}
    (calls : List (CheckSupport.Call (Nat × σ × Table Key) Key Nat))
    (ran : ∀ c ∈ calls, c.Ran (checkOps read pre v ds raw)) :
    ∃ heaps : List σ, ∀ f : Window σ, f.Covers heaps → ∀ c ∈ calls,
      c.Replays (checkOps read pre v ds (f.operations raw)) f.RepresentsState := by
  induction calls with
  | nil => exact ⟨[],by simp⟩
  | cons c cs ih =>
    obtain ⟨front,one⟩ := Window.call_support raw (ran c List.mem_cons_self)
    obtain ⟨tail,rest⟩ := ih (fun q mem => ran _ (List.mem_cons_of_mem _ mem))
    refine ⟨front ++ tail,?_⟩
    intro f cover q mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact one f (fun h inside => cover h (List.mem_append_left _ inside))
    · exact rest f (fun h inside => cover h (List.mem_append_right _ inside)) _ later

theorem Window.check_support (raw : CheckTranscript.Operations σ) {read : Reader}
    {pre : List DeclarationEntry} {v : View ids} {ds : List (DeclRow (Fin ids.length))}
    (done : CheckCallLog.check (checkOps read pre v ds raw) depth xs w goal start = some (out,last,records)) :
    ∃ heaps : List σ, ∀ f : Window σ, f.Covers heaps → ∀ t, f.RepresentsState start t →
      ∃ u log, CheckCallLog.check (checkOps read pre v ds (f.operations raw)) depth xs w goal t =
        some (out,u,log) ∧ f.RepresentsState last u ∧ log.map f.record = records := by
  obtain ⟨calls,ran,replay⟩ := CheckSupport.run_support _ (CheckCallLog.erase_check done)
  obtain ⟨heaps,primitives⟩ := primitive_heaps raw calls ran
  refine ⟨heaps,?_⟩
  intro f cover t input
  obtain ⟨u,localRun,after⟩ := replay _ f.RepresentsState (f.check_readers raw read pre v ds)
    (primitives f cover) t input
  obtain ⟨log,localLog,_⟩ := CheckCallLog.record_check localRun
  have mapped := (CheckProjection.check_projected (f.check_effects raw read pre v ds) input.1 localLog).2.1
  rw [input.2,done] at mapped
  exact ⟨u,log,localLog,after,(congrArg (fun p => p.2.2) (Option.some.inj mapped)).symm⟩

-- The first slot holds the incoming heap. A repeated state may occupy
-- several slots. The exact raw return is independent of which slot is found.
private def windowOf [DecidableEq σ] (start : σ) (heaps : List σ) : Window σ where
  count := heaps.length
  evaluate := fun i => (start::heaps)[i.val]
  decideHeap := inferInstance

private theorem windowOf_covers [DecidableEq σ] (start : σ) (heaps : List σ) :
    (windowOf start heaps).Covers heaps := by
  intro h member
  obtain ⟨n,hn,eq⟩ := List.getElem_of_mem member
  exact ⟨⟨n+1,by change n+1 < heaps.length+1; omega⟩,eq⟩

-- An accepted raw check supplies its own finite execution, including every
-- inference record. The whole space of possible Rust heaps may be infinite.
theorem execution_covering_of_accepted {read : Reader} {v : View ids} {src : Source σ}
    (packed : projectDeclarations v pre = some ds)
    (accepted : src.check read v pre 0 w goal start = (true,finish))
    (extra : List σ) :
    ∃ e : Execution read v pre ds src w goal start finish, e.toInvocation.toWindow.Covers extra := by
  classical
  cases start with
  | none => simp [Source.check,CheckTranscript.perform] at accepted
  | some pair =>
    obtain ⟨budget,heap⟩ := pair
    let raw := src.operations pre w goal (budget,heap)
    let initial : Nat × σ × Table Key := (budget,heap,fun _ => none)
    have verdict := accepted
    simp only [Source.check,CheckTranscript.perform,packed] at verdict
    change (match CheckFormed.run (checkOps read pre v ds raw) (ids.idxOf w + 1) [] w goal initial with
      | some (.checked _,b,h,_) => (true,some (b,h))
      | some (.mismatch _ _,b,h,_) => (false,some (b,h))
      | none => (false,none)) = _ at verdict
    cases result : CheckFormed.run (checkOps read pre v ds raw) (ids.idxOf w + 1) [] w goal initial with
    | none => rw [result] at verdict; cases verdict
    | some pair =>
      obtain ⟨out,left,last,table⟩ := pair
      rw [result] at verdict
      cases out with
      | mismatch => cases verdict
      | checked ys =>
        have output := congrArg Prod.snd verdict
        obtain ⟨records,done,_⟩ := CheckCallLog.record_check result
        obtain ⟨heaps,replay⟩ := Window.check_support raw done
        let f := windowOf heap (heaps ++ extra)
        have covers := windowOf_covers heap (heaps ++ extra)
        let i : Invocation src pre w goal := { toWindow := f, entry := 0, budget := budget }
        have input : f.RepresentsState initial (budget,i.entry.succ,fun _ => none) := ⟨Fin.succ_ne_zero i.entry,rfl⟩
        obtain ⟨⟨remain,j,cache⟩,log,logged,rel,_⟩ := replay f (fun h m => covers h (List.mem_append_left _ m)) _ input
        cases j using Fin.cases with
        | zero => exact False.elim (rel.1 rfl)
        | succ ix =>
          exact ⟨{ toInvocation := i, exit := ix, remaining := remain, table := cache, restored := ys,
                   records := log, input := rfl, logged := logged,
                   output := output.symm.trans (congrArg (fun st => some (st.1,st.2.1)) rel.2.symm) },
                 fun h m => covers h (List.mem_append_right _ m)⟩

theorem execution_of_accepted {read : Reader} {v : View ids} {src : Source σ}
    (packed : projectDeclarations v pre = some ds)
    (accepted : src.check read v pre 0 w goal start = (true,finish)) :
    Nonempty (Execution read v pre ds src w goal start finish) := by
  obtain ⟨e,_⟩ := execution_covering_of_accepted packed accepted []
  exact ⟨e⟩

theorem accepted_iff_execution {read : Reader} {v : View ids} {src : Source σ}
    (packed : projectDeclarations v pre = some ds) :
    src.check read v pre 0 w goal start = (true,finish) ↔
      Nonempty (Execution read v pre ds src w goal start finish) :=
  ⟨execution_of_accepted packed,fun ⟨e⟩ => e.actual packed⟩

#print axioms Window.check_support
#print axioms execution_covering_of_accepted
#print axioms execution_of_accepted
#print axioms accepted_iff_execution
end Omega.Strengthening.Runtime.PhysicalCheckReturn
