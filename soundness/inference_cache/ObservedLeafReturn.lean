import ArenaComparison
import ObservedInvocation

namespace Omega.Strengthening.Runtime.ObservedLeafReturn
open ArenaGrants StoredGraph CacheScope.Session RecursiveInference
open Omega.DriverFlow Omega.DriverFlow.Handles

-- The two readers belong to the invocation's own heap positions. For a
-- variable, the lexical stack selects the stored type before the lift.
def check (before after : Reader) (v : View ids) (pre : List DeclarationEntry)
    (hs : List (Fin ids.length)) (h k : Key) : Bool :=
  match before h with
  | some (.sort u) => match after k with | some (.sort l) => decide (u < 2^32-1 ∧ l = u+1) | _ => false
  | some (.constant n) =>
    match pre[n]? with
    | some e => e.ordinary && decide (e.levelArity = 0 ∧ k = e.type) && (after k).isSome
    | none => false
  | some (.variable n) =>
    if n < 2^32-1 ∧ n < hs.length then
      match hs[hs.length-1-n]?, rank ids h, rank ids k with
      | some b, some _, some _ =>
        VariableWrites.checked before after n ids[b.val] k (treeAt (v.graph []) b)
      | _,_,_ => false
    else false
  | _ => false

theorem observed {before after read : Reader} {v : View ids} {pre : List DeclarationEntry}
    {ds : List (DeclRow (Fin ids.length))} {hs : List (Fin ids.length)}
    (inputs : BetaReadback.Keeps before read) (outputs : BetaReadback.Keeps after read)
    (ok : check before after v pre hs h k = true) :
    OrdinaryInference.Observation read v pre ds hs h k := by
  unfold check at ok
  cases source : before h with
  | none => simp [source] at ok
  | some row =>
    rw [source] at ok
    cases row <;> dsimp only at ok
    case sort u =>
      split at ok
      · obtain ⟨room,rfl⟩ := of_decide_eq_true ok
        exact .literal (inputs _ _ source) room (outputs _ _ (by assumption))
      · contradiction
    case constant n =>
      cases decl : pre[n]? with
      | none => simp [decl] at ok
      | some e =>
        simp only [decl, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨_,_,rfl⟩,_⟩ := ok
        exact .name (inputs _ _ source) decl
    case «variable» n =>
      split at ok
      · rename_i bound
        cases slot : hs[hs.length-1-n]? with
        | none => simp [slot] at ok
        | some b =>
          cases rh : rank ids h with
          | none => simp [slot,rh] at ok
          | some i =>
            cases rk : rank ids k with
            | none => simp [slot,rh,rk] at ok
            | some j =>
              simp only [slot,rh,rk] at ok
              have out : VariableWrites.Return read n ids[b.val] k :=
                ⟨before,after,treeAt (v.graph []) b,inputs,outputs,ok⟩
              have found : (hs.map (fun f => ids[f.val]))[hs.length-1-n]? = some ids[b.val] := by
                simp [List.getElem?_map,slot]
              have result := OrdinaryInference.Observation.var (v:=v) (pre:=pre) (ds:=ds)
                i j (rank_sound rh ▸ inputs _ _ source) bound.2 found (rank_sound rk ▸ out)
              simpa only [rank_sound rh,rank_sound rk] using result
      · contradiction
    all_goals contradiction

-- The compiler's leaf program chooses the binding, successor or declaration
-- and calls the supplied arena operations. Check the rows at the heap after
-- scope lookup and at the heap the primitive actually returns.
def fresh (a : ArenaOperations σ) (v : View ids) (pre : List DeclarationEntry)
    (hs : List (Fin ids.length)) (q : Request Locals Key) (start : σ) : Option (Key × σ) := do
  let bindings := hs.map (fun i => ids[i.val])
  let (scope,before) := LeafCache.selectedScope a.leaves bindings q.term start
  guard (scope = q.key.1 ∧ q.closed = (a.required q.term start == some 0))
  let row ← a.read q.term before
  let (.ok k,after) ← LeafCache.compute a.leaves pre bindings row before | none
  if check (fun h => a.read h before) (fun h => a.read h after) v pre hs q.term k then
    return (k,after)
  else none

theorem fresh_observed {read : Reader} {v : View ids} {pre : List DeclarationEntry}
    {ds : List (DeclRow (Fin ids.length))} {a : ArenaOperations σ}
    (history : ArenaAllocationLog.Receipt a limit read ids)
    (done : fresh a v pre hs q first = some (k,last)) :
    q.closed = (a.required q.term first == some 0) ∧ OrdinaryInference.Observation read v pre ds hs q.term k := by
  unfold fresh at done
  dsimp only at done
  obtain ⟨_,flags,done⟩ := Option.bind_eq_some_iff.mp done
  have closed : q.closed = (a.required q.term first == some 0) := by
    by_cases same : q.closed = (a.required q.term first == some 0)
    · exact same
    · simp [guard,same] at flags
  obtain ⟨row,_,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨answer,after⟩,_,done⟩ := Option.bind_eq_some_iff.mp done
  cases answer with
  | error _ => contradiction
  | ok out =>
    dsimp only at done
    split at done
    · cases done
      exact ⟨closed,observed (fun _ _ r => history.row r) (fun _ _ r => history.row r) (by assumption)⟩
    · contradiction

-- A physical cut spans the miss, delivery, and cache store. Its checked
-- endpoints determine the query, returned key, table, and singleton write.
theorem child {read : Reader} {v : View ids} {pre : List DeclarationEntry}
    {ds : List (DeclRow (Fin ids.length))} {a : ArenaOperations σ}
    {events : List ScopeSession.Event} {first last : ArenaComparison.State σ}
    {q : Request Locals Key} {hs : List (Fin ids.length)} {bs : List Key}
    {caller : List (Slot Locals Key)} {points : List (ObservedHandleStep.Snapshot Locals Key)}
    (history : ArenaAllocationLog.Receipt a limit read ids)
    (opening : points.head?.map (·.point) = some (.infer q))
    (cut : ObservedInvocation.leafCut points caller first.2.2 =
      some ⟨k,last.2.2,[⟨q,k⟩],[]⟩)
    (names : hs.map (fun i => ids[i.val]) = bs)
    (context : readBindings (v.graph ds) hs = some q.context)
    (scope : q.closed = false → (⟨bs,q.localScope⟩ : ScopeSession.Event) ∈ events)
    (done : fresh a v pre hs q first.2.1 = some (k,last.2.1)) :
    Nonempty (ArenaComparison.Child read v pre ds a events first bs q.term k last) := by
  obtain ⟨entry,rest,rfl⟩ := List.exists_cons_of_ne_nil (show points ≠ [] by rintro rfl; cases opening)
  obtain ⟨second,rest,rfl⟩ := List.exists_cons_of_ne_nil (show rest ≠ [] by rintro rfl; cases cut)
  obtain ⟨third,rest,rfl⟩ := List.exists_cons_of_ne_nil (show rest ≠ [] by rintro rfl; cases cut)
  cases rest <;> try contradiction
  have start : entry.point = .infer q := Option.some.inj opening
  refine ⟨⟨hs,q,caller,[⟨q,k⟩],names,context,rfl,ObservedInvocation.cut_sound start cut,?_⟩⟩
  intro w member
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨closed,typed⟩ := fresh_observed (ds:=ds) history done
  exact ⟨hs,(first.1,first.2.1),closed,names ▸ scope,context,typed⟩

#print axioms observed
#print axioms fresh_observed
#print axioms child
end Omega.Strengthening.Runtime.ObservedLeafReturn
