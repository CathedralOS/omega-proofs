import ContextReturns

namespace Omega.Strengthening.Runtime.LambdaChecks
open ArenaGrants StoredGraph CacheScope.Session VariableWrites
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

abbrev Returns := List (List Key × Key × Key)
abbrev Samples := List (RecordedScheduler.Sample Key)

private def inferred (rs : Returns) (bs : List Key) (h : Key) :=
  (rs.find? fun e => e.1 == bs && e.2.1 == h).map (fun e => e.2.2)

private theorem inferred_mem {rs : Returns} (ok : inferred rs bs h = some k) : (bs,h,k) ∈ rs := by
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp ok
  have eq := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  exact eq.1 ▸ eq.2 ▸ List.mem_of_find?_eq_some found

private def formed (ss : Samples) (bs : List Key) (w g : Key) := ss.any fun s =>
  s.bindings == bs && match s.action with
    | .formed t goal _ => t == w && goal == g
    | _ => false

private def compares (ss : Samples) (role : String) (bs : List Key) (a b : Key) := ss.any fun s =>
  s.bindings == bs && s.frames.head?.map (·.name) == some role && match s.action with
    | .convert l r _ => l == a && r == b
    | _ => false

-- Each lambda must use the domain and body of the physical witness and the
-- domain and codomain of the requested Pi. For a leaf, the two comparison
-- operands can occupy different arena rows while reading as the same type.
def check (rd : Reader) (eqRows : Key → Key → Bool) (rs : Returns) (ss : Samples) :
    Nat → List Key → Key → Key → Bool
  | 0, _, _, _ => false
  | fuel+1, bs, w, g =>
    if formed ss bs w g then
      match rd w, rd g with
      | some (.lambda d b), some (.pi e c) =>
        match inferred rs bs d with
        | some k =>
          (match rd k with | some (.sort _) => true | _ => false) &&
          compares ss "Compared.Annotation" bs d e && eqRows e d &&
          check rd eqRows rs ss fuel (bs ++ [d]) b c
        | none => false
      | _, _ =>
        match inferred rs bs w with
        | some k => compares ss "Compared.Check" bs k g && eqRows g k
        | none => false
    else false

theorem synthesis {rd : Reader} {eqRows : Key → Key → Bool} {rs : Returns}
    (same : ∀ {l r t}, eqRows l r = true → Reads rd r t → Reads rd l t)
    (typed : ∀ {bs h k ctx}, (bs,h,k) ∈ rs → Stack rd bs.reverse ctx → PhysicalTyping rd sig ctx h k)
    (done : check rd eqRows rs ss fuel bs w g = true) (stack : Stack rd bs.reverse ctx) :
    PhysicalTyping rd sig ctx w g := by
  induction fuel generalizing bs w g ctx with
  | zero => contradiction
  | succ fuel ih =>
    simp only [check] at done
    split at done <;> try contradiction
    split at done
    · rename_i d b e c witness goal
      split at done
      · rename_i k call
        simp only [Bool.and_eq_true] at done
        obtain ⟨⟨⟨sort,compare⟩,domainEq⟩,bodyCheck⟩ := done
        obtain ⟨A,X,ha,hx,dom⟩ := typed (inferred_mem call) stack
        split at sort <;> try contradiction
        rename_i i level
        have ex := Reads.same_term hx (show Reads rd k (erase (.univ i : Tm ctx.depth)) from .univ level)
        subst X
        have extended : Stack rd (bs ++ [d]).reverse ⟨ctx.depth+1,.ext ctx.ctx A⟩ := by
          simpa using Stack.extend stack ha
        obtain ⟨body,T,hw,hg,under⟩ := ih bodyCheck extended
        exact ⟨.lam A body,.pi A T,.lam witness ha hw,.pi goal (same domainEq ha) hg,.lam dom .refl under⟩
      · contradiction
    · split at done
      · rename_i k call
        simp only [Bool.and_eq_true] at done
        obtain ⟨t,T,tw,ty,j⟩ := typed (inferred_mem call) stack
        exact ⟨t,T,tw,same done.2 ty,j⟩
      · contradiction

-- Each layer requires a recorded CheckFormed sample at its own witness,
-- goal and binders. The trace length bounds the recursive readback.
theorem public_check {host : Host Key (List Key) Key} {trace : RecordedScheduler.Trace Key}
    (accepted : RecordedScheduler.accepts rules host w g trace = some result)
    {rd : Reader} {v : View ids} (live : reindex rd ids = some v)
    (typed : ∀ {bs h k ctx}, (bs,h,k) ∈ DirectLambdaReturn.returns result.events →
      Stack rd bs.reverse ctx → PhysicalTyping rd sig ctx h k)
    (done : check rd (StructuralRows.equalRows v [])
      (DirectLambdaReturn.returns result.events) trace.samples trace.samples.length [] w g = true) :
    CallTrace.Execution host (.ready (publicCheck w g) [] (fun _ => none)) result.cursor.table result.writes result.events ∧
    CheckedHandles rd sig w g := by
  have same {l r t} (ok : StructuralRows.equalRows v [] l r = true) (rhs : Reads rd r t) :=
    StructuralRows.equalRows_read live ok rhs
  obtain ⟨t,T,wit,goal,syn⟩ := synthesis (ctx:=⟨0,.empty⟩) same typed done .empty
  exact ⟨RecordedScheduler.accepts_sound accepted,t,T,wit,goal,_,syn,_,.refl,.refl⟩

#print axioms public_check
end Omega.Strengthening.Runtime.LambdaChecks
