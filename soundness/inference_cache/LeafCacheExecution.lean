import LeafCacheProgram
import OrdinaryInference

namespace Omega.Strengthening.Runtime.LeafCache
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles

-- The interpreter for the compiled path can write a key only after the
-- leaf operation returned that key. Hits and failures keep the original table.
inductive Execution (ops : Primitives σ) (pre : List DeclarationEntry) (hs : List Key)
    (h : Key) (table : Table Key) (scope : Nat) (start : σ) : Result σ → Prop where
  | hit (found : table (scope,h) = some k) :
      Execution ops pre hs h table scope start ⟨scope,start,table,.hit k⟩
  | stored {next : σ} (absent : table (scope,h) = none) (row : ops.read h start = some r)
      (computed : compute ops pre hs r start = some (.ok k,next)) :
      Execution ops pre hs h table scope start ⟨scope,next,put table (scope,h) k,.stored k⟩
  | refused {next : σ} (absent : table (scope,h) = none) (row : ops.read h start = some r)
      (computed : compute ops pre hs r start = some (.error e,next)) :
      Execution ops pre hs h table scope start ⟨scope,next,table,.refused e⟩

theorem execution {scope : Nat} (selected : selectedScope ops hs h initial = (scope,start)) :
    run ops pre hs h table initial = some result ↔ Execution ops pre hs h table scope start result := by
  constructor
  · intro done
    cases found : table (scope,h) with
    | some k =>
      simp [run,selected,found] at done
      exact done ▸ .hit found
    | none =>
      cases row : ops.read h start with
      | none => simp [run,selected,found,row] at done
      | some r =>
        cases computed : compute ops pre hs r start with
        | none => simp [run,selected,found,row,computed] at done
        | some pair =>
          obtain ⟨answer,next⟩ := pair
          cases answer <;> simp [run,selected,found,row,computed] at done
          · exact done ▸ .refused found row computed
          · exact done ▸ .stored found row computed
  · intro evidence
    cases evidence with
    | hit found => simp [run,selected,found]
    | stored found row computed | refused found row computed => simp [run,selected,found,row,computed]

structure PrimitiveReads (read : Reader) (ids : List Key) (ops : Primitives σ) : Prop where
  row : ∀ {h r s}, ops.read h s = some r → read h = some r
  inserted : ∀ {l s out next}, ops.insertSort l s = some (out,next) →
    out ∈ ids ∧ read out = some (.sort l)
  shifted : ∀ {b i s out next}, ops.shift b (i+1) s = some (out,next) →
    out ∈ ids ∧ Nonempty (VariableWrites.Return read i b out)
  emptyLevels : ∀ {b s out next}, ops.instantiate b s = (.ok out,next) → b = out

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))}

private def index (ids : List Key) (key : Key) (present : key ∈ ids) : Fin ids.length :=
  ⟨ids.idxOf key,List.idxOf_lt_length_iff.mpr present⟩

theorem compute_observed {ops : Primitives σ} {next : σ} (packed : projectDeclarations v pre = some ds) (prim : PrimitiveReads read ids ops)
    {hs : List (Fin ids.length)} (tracked : h ∈ ids) (readRow : ops.read h s = some r)
    (computed : compute ops pre (hs.map (fun i => ids[i.val])) r s = some (.ok out,next)) :
    out ∈ ids ∧ OrdinaryInference.Observation read v pre ds hs h out := by
  have source := prim.row readRow
  cases r with
  | «variable» i =>
    by_cases bound : i < 2^32-1 ∧ i < hs.length
    · have inside : hs.length-1-i < hs.length := by omega
      let stored := ids[hs[hs.length-1-i].val]
      have position : (hs.map (fun j => ids[j.val]))[hs.length-1-i]? = some stored := by simp [stored,inside]
      have actual : (ops.shift stored (i+1) s).bind (fun p => some (Except.ok p.1,p.2)) = some (Except.ok (ε:=Fault) out,next) := by
        simpa [compute,bound,inside,stored] using computed
      cases shifted : ops.shift stored (i+1) s with
      | none => simp [shifted] at actual
      | some effect =>
        obtain ⟨result,afterShift⟩ := effect
        obtain ⟨rfl,rfl⟩ : result = out ∧ afterShift = next := by simpa [shifted] using actual
        obtain ⟨mem,⟨ret⟩⟩ := prim.shifted shifted
        let a := index ids h tracked
        let b := index ids result mem
        have subject : ids[a.val] = h := List.getElem_idxOf a.isLt
        have child : ids[b.val] = result := List.getElem_idxOf b.isLt
        refine ⟨mem,?_⟩
        rw [← subject,← child]
        exact .var a b (subject ▸ source) bound.2 position (child ▸ ret)
    · simp [compute,bound] at computed
  | sort l =>
    by_cases room : l < 2^32-1
    · cases ins : ops.insertSort (l+1) s with
      | none => simp [compute,room,ins] at computed
      | some effect =>
        obtain ⟨result,last⟩ := effect
        obtain ⟨rfl,rfl⟩ : result = out ∧ last = next := by simpa [compute,room,ins] using computed
        obtain ⟨mem,row⟩ := prim.inserted ins
        exact ⟨mem,.literal source room row⟩
    · simp [compute,room] at computed
  | constant i =>
    cases hit : pre[i]? with
    | none => simp [compute,hit] at computed
    | some e =>
      by_cases mono : e.levelArity = 0
      · cases inst : ops.instantiate e.type s with | mk ans last =>
        cases ans with
        | error => simp [compute,hit,mono,inst] at computed
        | ok result =>
          obtain ⟨rfl,rfl⟩ : result = out ∧ last = next := by simpa [compute,hit,mono,inst] using computed
          obtain ⟨r,_,physical⟩ := projected_entry packed hit
          have eq := prim.emptyLevels inst
          refine ⟨?_,eq ▸ .name source hit⟩
          rw [← eq,← physical]
          exact List.getElem_mem _
      · simp [compute,hit,mono] at computed
  | _ => simp [compute] at computed

def request (ops : Primitives σ) (bindings : List Key) (ctx : Locals) (h : Key) (state : σ) : Request Locals Key :=
  ⟨ctx,h,ops.required h state == some 0,(selectedScope ops bindings h state).1⟩

theorem selected_key (ops : Primitives σ) (bindings : List Key) (ctx : Locals) (h : Key) (s : σ) :
    (request ops bindings ctx h s).key = ((selectedScope ops bindings h s).1,h) := by
  cases eq : ops.required h s with
  | none => simp [request,Request.key,eq]
  | some l => cases l <;> simp [request,Request.key,selectedScope,eq]

-- On an actual return this proves the next cache history as well as typing.
-- In particular a sequence of calls may reuse an earlier writer's result.
def Admitted (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length))) (limit : Nat)
    (scopes : Nat → Option Locals) (q : Request Locals Key) (initial : Table Key) (result : Result σ) : Prop :=
  PhysicalHistory v ds (signature (v.graph ds)) limit scopes read result.table ∧
  match result.event with
  | .refused _ => result.table = initial
  | .hit out | .stored out =>
    PhysicalTyping read (signature (v.graph ds)) q.context q.term out ∧ result.table q.key = some out ∧
    ∀ tail, Run Compiled.operands Omega.DriverFlow.Compiled.program
      ⟨.infer q,tail,initial⟩ ⟨.inferred out,tail,result.table⟩
      (match result.event with | .stored _ => [⟨q,out⟩] | _ => [])

theorem checked (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    {hs : List (Fin ids.length)} (context : readBindings (v.graph ds) hs = some ctx)
    (prim : PrimitiveReads read ids ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (wanted : RecordedRequest v ds limit scopes (request ops (hs.map (fun i => ids[i.val])) ctx h s))
    (ran : run ops pre (hs.map (fun i => ids[i.val])) h initial s = some result) :
    Admitted read v ds limit scopes (request ops (hs.map (fun i => ids[i.val])) ctx h s) initial result := by
  let bindings := hs.map (fun i => ids[i.val])
  let q := request ops bindings ctx h s
  change RecordedRequest v ds limit scopes q at wanted
  cases sel : selectedScope ops bindings h s with | mk scopeID start =>
    have key : q.key = (scopeID,h) := by simpa [q,sel] using selected_key ops bindings ctx h s
    have steps := (execution sel).mp ran
    cases steps with
    | @hit k found =>
      have present : initial q.key = some k := key ▸ found
      exact ⟨past,arena_handle_return live past wanted (Compiled.hit_path present) (by intro _ hw; contradiction),
        present,fun _ => Compiled.hit_path present⟩
    | @stored r k next absent row computed =>
      obtain ⟨idx,ranked,_⟩ := (show RecordedRequest v ds limit scopes q from wanted)
      have subject : ids[idx.val] = h := rank_sound ranked
      have mem : h ∈ ids := subject ▸ List.getElem_mem idx.isLt
      obtain ⟨tracked,tree⟩ := compute_observed packed prim mem row computed
      have typed := OrdinaryInference.typed live packed tree context
      have full (tail : List (Slot Locals Key)) :=
        Compiled.miss_path (tail:=tail) (q:=q) (initial:=initial) (key ▸ absent) k
      have history : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read (put initial q.key k) := by
        apply PhysicalHistory.run past (full [])
        intro w hw
        obtain rfl : w = ⟨q,k⟩ := List.mem_singleton.mp hw
        exact ⟨wanted,tracked,typed⟩
      unfold Admitted
      simp only
      rw [← key]
      exact ⟨history,typed,(show put initial q.key k q.key = some k by simp [put]),full⟩
    | refused _ _ _ => exact ⟨past,rfl⟩

-- A suspended parent observes this call at its exact submitted request. The
-- child handle comes from running the cache program with the live operands.
structure Miss (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (w : Write Locals Key) where
  State : Type
  ops : Primitives State
  prim : PrimitiveReads read ids ops
  hs : List (Fin ids.length)
  state : State
  table : Table Key
  result : Result State
  context : readBindings (v.graph ds) hs = some w.request.context
  submitted : request ops (hs.map (fun i => ids[i.val])) w.request.context w.request.term state = w.request
  ran : run ops pre (hs.map (fun i => ids[i.val])) w.request.term table state = some result
  returned : result.event = .stored w.child

theorem miss_observed (packed : projectDeclarations v pre = some ds)
    (tracked : w.request.term ∈ ids) (miss : Miss read v pre ds w) :
    w.child ∈ ids ∧ OrdinaryInference.Observation read v pre ds miss.hs w.request.term w.child := by
  obtain ⟨σ,ops,prim,hs,initial,table,res,_,_,ran,returned⟩ := miss
  cases sel : selectedScope ops (hs.map (fun i => ids[i.val])) w.request.term initial with | mk key state =>
    cases (execution sel).mp ran with
    | hit _ | refused _ _ _ => contradiction
    | stored _ row computation =>
      cases returned
      exact compute_observed packed prim tracked row computation

#print axioms miss_observed
#print axioms checked
#print axioms selected_key
#print axioms execution
#print axioms compute_observed
end Omega.Strengthening.Runtime.LeafCache
