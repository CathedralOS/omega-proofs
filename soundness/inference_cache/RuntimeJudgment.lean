import SessionCache
import RuntimeArena

namespace Omega.Strengthening.Runtime
open ArenaGrants CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow.Compiled (program)

-- Both the writer and the reader speak about finite trees of the runtime
-- arena. The intermediate graph ordinals have no place in their judgment.
def PhysicalTyping (read : Reader) (s : Sig) (ctx : Locals) (subject result : Key) : Prop :=
  ∃ t T, Reads read subject (erase t) ∧ Reads read result (erase T) ∧ Synth s ctx.ctx t T

theorem Reads.same_term {x y : Tm n} (first : Reads rd h (erase x)) (second : Reads rd h (erase y)) : x = y :=
  Option.some.inj (((scope_exact _ _ x).mpr rfl).symm.trans ((scope_exact _ _ y).mpr (unique_read first second)))

theorem PhysicalTyping.at_reads {ctx : Locals} {a T : Tm ctx.depth} (typed : PhysicalTyping rd sig ctx h k)
    (left : Reads rd h (erase a)) (right : Reads rd k (erase T)) : Synth sig ctx.ctx a T := by
  obtain ⟨x,X,hx,hX,judgment⟩ := typed
  exact Reads.same_term hx left ▸ Reads.same_term hX right ▸ judgment

variable {read : Reader} {ids : List Key} {v : View ids}

theorem physical_typing_iff (ok : reindex read ids = some v) (ds : List (DeclRow (Fin ids.length)))
    (s : Sig) (ctx : Locals) (h k : Fin ids.length) :
    PhysicalTyping read s ctx ids[h.val] ids[k.val] ↔ TypedHandles (v.graph ds) s ctx h k := by
  simp only [PhysicalTyping,TypedHandles,physical_readback ok ds]

theorem physical_return (ok : reindex read ids = some v) (ds : List (DeclRow (Fin ids.length)))
    (q : Request Locals (Fin ids.length)) (wanted : CacheScope.Session.Seen (v.graph ds) limit scopes q)
    (past : History (v.graph ds) s limit scopes initial)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : ∀ w ∈ hist, CacheScope.Session.Seen (v.graph ds) limit scopes w.request ∧
      PhysicalTyping read s w.request.context ids[w.request.term.val] ids[w.child.val]) :
    PhysicalTyping read s q.context ids[q.term.val] ids[k.val] := by
  apply (physical_typing_iff ok ds ..).mpr
  apply inferred_result past wanted run
  intro w hw
  obtain ⟨seen,child⟩ := writes w hw
  exact ⟨seen,(physical_typing_iff ok ds ..).mp child⟩

def rank (ids : List Key) (h : Key) := StoredGraph.handle ids.length (ids.idxOf h)

theorem rank_sound {h : Key} {ids : List Key} {i : Fin ids.length} (found : rank ids h = some i) :
    ids[i.val] = h := by
  unfold rank StoredGraph.handle at found
  split at found <;> cases found
  exact List.getElem_idxOf ‹_›

private def ordinalRequest (q : Request Locals Key) (i : Fin n) : Request Locals (Fin n) :=
  ⟨q.context,i,q.closed,q.localScope⟩

def RecordedRequest (v : View ids) (ds : List (DeclRow (Fin ids.length))) (limit : Nat) (scopes : Nat → Option Locals) (q : Request Locals Key) : Prop :=
  ∃ i, rank ids q.term = some i ∧ CacheScope.Session.Seen (v.graph ds) limit scopes (ordinalRequest q i)

-- A result can be a newly allocated handle. The postorder used for the readback
-- includes both the term and its result before transporting the writer's typing.
def RecordedTyping (ids : List Key) (read : Reader) (s : Sig) (ctx : Locals) (h k : Key) :=
  k ∈ ids ∧ PhysicalTyping read s ctx h k

theorem physical_keys (ok : reindex read ids = some v) (ds s limit scopes) :
    Transports (RecordedRequest v ds limit scopes) (RecordedTyping ids read s) := by
  intro q dest k seen target key typed
  obtain ⟨i,hi,source⟩ := seen
  obtain ⟨j,hj,destination⟩ := target
  have termEq := congrArg Prod.snd key
  change q.term = dest.term at termEq
  rw [← termEq,hi] at hj
  cases hj
  obtain ⟨mem,known⟩ := typed
  have lt := List.idxOf_lt_length_iff.mpr mem
  let ix : Fin ids.length := ⟨ids.idxOf k,lt⟩
  have resultEq : ids[ix.val] = k := List.getElem_idxOf lt
  have readAt := physical_typing_iff ok ds s q.context i ix
  rw [rank_sound hi,resultEq] at readAt
  have key' : (ordinalRequest q i).key = (ordinalRequest dest i).key :=
    Prod.ext (show q.key.1 = dest.key.1 from congrArg Prod.fst key) rfl
  have next := same_key (v.graph ds) s limit scopes source destination key' (readAt.mp known)
  have readThere := physical_typing_iff ok ds s dest.context i ix
  rw [rank_sound hi,termEq,resultEq] at readThere
  exact ⟨mem,readThere.mpr next⟩

-- This time the compiled rules, their tables and every suspended write carry
-- the two-coordinate arena keys directly, including the result returned on a hit.
inductive PhysicalHistory (v : View ids) (ds s limit scopes) (read : Reader) : Table Key → Prop where
  | empty : PhysicalHistory v ds s limit scopes read (fun _ => none)
  | run : PhysicalHistory v ds s limit scopes read src.table →
      Run Compiled.operands program src dst hist →
      (∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧
        RecordedTyping ids read s w.request.context w.request.term w.child) →
      PhysicalHistory v ds s limit scopes read dst.table

private theorem previous_result (ok : reindex read ids = some v)
    (past : PhysicalHistory v ds s limit scopes read tbl)
    (wanted : RecordedRequest v ds limit scopes q) (found : tbl q.key = some k) :
    RecordedTyping ids read s q.context q.term k := by
  induction past generalizing k with
  | empty => contradiction
  | run _ run writes ih =>
    exact replay_valid (physical_keys ok ds s limit scopes) wanted (fun h => ih (k := h)) writes
      ((Compiled.all_entries run q.key).symm.trans found)

theorem arena_handle_return (ok : reindex read ids = some v)
    (past : PhysicalHistory v ds s limit scopes read initial) (wanted : RecordedRequest v ds limit scopes q)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧
      RecordedTyping ids read s w.request.context w.request.term w.child) :
    PhysicalTyping read s q.context q.term k :=
  (Compiled.decoded_reuse (physical_keys ok ds s limit scopes) wanted run
    (fun _ => previous_result ok past wanted) writes).2

namespace StructuralRows
open StoredGraph

variable {read : Reader} {ids : List Key} {v : View ids} {ds : List (DeclRow (Fin ids.length))}

-- Validate a structural comparison record by inspecting both physical trees.
-- Missing keys fail, even when both are missing. Different keys may agree.
private def sameTreeRows (g : Graph) : Nat → Fin g.size → Fin g.size → Bool
  | 0,_,_ => false
  | n+1,i,j =>
    match g.sourceRow i,g.sourceRow j with
    | .variable a,.variable b | .constant a,.constant b | .sort a,.sort b => a == b
    | .pi a b,.pi c d | .lambda a b,.lambda c d | .apply a b,.apply c d =>
      sameTreeRows g n (widen i a) (widen j c) && sameTreeRows g n (widen i b) (widen j d)
    | _,_ => false

private theorem sameTreeRows_iff (g : Graph) (i j : Fin g.size) (enough : i.val < fuel) :
    sameTreeRows g fuel i j = true ↔ treeAt g i = treeAt g j := by
  induction fuel generalizing i j with
  | zero => omega
  | succ n ih =>
    have child (a : Fin i.val) (b : Fin j.val) :=
      ih (widen i a) (widen j b) (show a.val < n by have := a.isLt; omega)
    conv => rhs; lhs; rw [treeAt]
    conv => rhs; rhs; rw [treeAt]
    cases l : g.sourceRow i <;> cases r : g.sourceRow j <;> simp [sameTreeRows,l,r,child]

def equalRows (v : View ids) (ds : List (DeclRow (Fin ids.length))) (left right : Key) : Bool :=
  match rank ids left,rank ids right with
  | some i,some j => sameTreeRows (v.graph ds) ids.length i j
  | _,_ => false

theorem equalRows_read (live : reindex read ids = some v)
    (equal : equalRows v ds leftKey rightKey = true) (goal : Reads read rightKey t) : Reads read leftKey t := by
  unfold equalRows at equal
  split at equal
  · rename_i i j left right
    have trees := (sameTreeRows_iff (v.graph ds) (fuel:=ids.length) i j i.isLt).mp equal
    have lhs := view_reads live ds i
    have rhs := view_reads live ds j
    rw [rank_sound left] at lhs
    rw [rank_sound right] at rhs
    rwa [trees,unique_read rhs goal] at lhs
  · contradiction

theorem equalRows_exact (live : reindex read ids = some v) (l : leftKey ∈ ids) (r : rightKey ∈ ids)
    (lhs : Reads read leftKey a) (rhs : Reads read rightKey b) :
    equalRows v ds leftKey rightKey = true ↔ a = b := by
  constructor
  · exact fun eq => unique_read lhs (equalRows_read live eq rhs)
  · intro eq
    let i : Fin ids.length := ⟨ids.idxOf leftKey,List.idxOf_lt_length_iff.mpr l⟩
    let j : Fin ids.length := ⟨ids.idxOf rightKey,List.idxOf_lt_length_iff.mpr r⟩
    have left : rank ids leftKey = some i := by simp [rank,handle,i,List.idxOf_lt_length_iff.mpr l]
    have right : rank ids rightKey = some j := by simp [rank,handle,j,List.idxOf_lt_length_iff.mpr r]
    simp only [equalRows,left,right]
    apply (sameTreeRows_iff (v.graph ds) (fuel:=ids.length) i j i.isLt).mpr
    have aRead := view_reads live ds i
    have bRead := view_reads live ds j
    rw [rank_sound left] at aRead
    rw [rank_sound right] at bRead
    exact (unique_read aRead lhs).trans (eq.trans (unique_read rhs bRead))

end StructuralRows

#print axioms physical_keys
#print axioms arena_handle_return
#print axioms physical_typing_iff
#print axioms physical_return
end Omega.Strengthening.Runtime
