import RuntimeTree

namespace Omega.Strengthening.Runtime
open ArenaGrants StoredGraph

-- The postorder traversal returns both coordinates of every handle. A recycled
-- slot can have a lower slot number than its children, so only traversal
-- positions, never raw slot numbers, order the reconstructed graph.
structure Key where
  slot : Nat
  generation : Nat
  deriving DecidableEq, Repr

theorem first_index_le (ids : List Key) (i : Fin ids.length) :
    ids.idxOf ids[i.val] ≤ i.val := by
  induction ids with
  | nil => exact Fin.elim0 i
  | cons k ks ih =>
    refine Fin.cases (motive := fun i : Fin (ks.length+1) => (k::ks).idxOf (k::ks)[i.val] ≤ i.val) (by simp) (fun j => ?_) i
    simp only [Fin.val_succ, List.getElem_cons_succ, List.idxOf_cons]
    split
    · omega
    · simpa using ih j

def mapRow (f : H → K) : TermRow H → TermRow K
  | .variable i => .variable i
  | .constant i => .constant i
  | .sort l => .sort l
  | .pi a b => .pi (f a) (f b)
  | .lambda a b => .lambda (f a) (f b)
  | .apply a b => .apply (f a) (f b)

def visitRow (f : H → Option K) : TermRow H → Option (TermRow K)
  | .variable i => some (.variable i)
  | .constant i => some (.constant i)
  | .sort l => some (.sort l)
  | .pi a b => return .pi (← f a) (← f b)
  | .lambda a b => return .lambda (← f a) (← f b)
  | .apply a b => return .apply (← f a) (← f b)

private def prior (ids : List Key) (i : Fin ids.length) (child : Key) : Option (Fin i.val) :=
  handle i.val ((ids.take i.val).idxOf child)

private theorem prior_sound {ids : List Key} {i : Fin ids.length} {j : Fin i.val} (hit : prior ids i k = some j) :
    ids[(widen i j).val] = k := by
  let prefixIds := ids.take i.val
  have len : prefixIds.length = i.val := by simp [prefixIds,Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  unfold prior handle at hit
  split at hit
  · rename_i lt
    cases hit
    have seen : prefixIds.idxOf k < prefixIds.length := len ▸ lt
    exact List.getElem_take.symm.trans (List.getElem_idxOf seen)
  · contradiction

def beforeRow (ids : List Key) (i : Fin ids.length) : TermRow Key → Prop
  | .variable _ | .constant _ | .sort _ => True
  | .pi a b | .lambda a b | .apply a b => a ∈ ids.take i.val ∧ b ∈ ids.take i.val

private theorem prior_defined {ids : List Key} {i : Fin ids.length} (earlier : k ∈ ids.take i.val) :
    ∃ j, prior ids i k = some j := by
  have small := List.idxOf_lt_length_iff.mpr earlier
  have eq : (ids.take i.val).length = i.val := by simp [Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  rw [eq] at small
  exact ⟨_,dite_eq_left small⟩

private theorem row_defined {ids : List Key} {i : Fin ids.length} (r : TermRow Key)
    (earlier : beforeRow ids i r) : ∃ d, visitRow (prior ids i) r = some d := by
  cases r with
  | «variable» _ | constant _ | sort _ => exact ⟨_,rfl⟩
  | pi a b | lambda a b | apply a b =>
    obtain ⟨_,ha⟩ := prior_defined earlier.1
    obtain ⟨_,hb⟩ := prior_defined earlier.2
    simp [visitRow,ha,hb]

private theorem row_maps {ids : List Key} {i : Fin ids.length} (r : TermRow Key) {d : TermRow (Fin i.val)}
    (hit : visitRow (prior ids i) r = some d) :
    mapRow (fun j => ids[(widen i j).val]) d = r := by
  cases r with
  | «variable» _ | constant _ | sort _ => cases hit; rfl
  | pi a b | lambda a b | apply a b =>
    simp [visitRow, Option.bind_eq_some_iff] at hit
    obtain ⟨_,ha,_,hb,rfl⟩ := hit
    simp [mapRow,prior_sound ha,prior_sound hb]

structure View (ids : List Key) where
  row : (i : Fin ids.length) → TermRow (Fin i.val)

abbrev View.graph (v : View ids) (ds : List (DeclRow (Fin ids.length))) : Graph :=
  ⟨ids.length,v.row,ds⟩

abbrev Reader := Key → Option (TermRow Key)
def denseRow (read : Reader) (ids : List Key) (i : Fin ids.length) : Option (TermRow (Fin i.val)) := do
  visitRow (prior ids i) (← read ids[i.val])

def reindex (read : Reader) (ids : List Key) : Option (View ids) :=
  if ok : ∀ i, (denseRow read ids i).isSome then
    some ⟨fun i => (denseRow read ids i).get (ok i)⟩
  else none

-- The Verus postorder contract puts each child before its parent. Duplicated
-- roots or shared children do not require another copy of their tree.
def Ordered (read : Reader) (ids : List Key) :=
  ∀ i : Fin ids.length, ∃ r, read ids[i.val] = some r ∧ beforeRow ids i r

variable {read : Reader} {ids : List Key} {v : View ids}

theorem ordered_reindexes (earlier : Ordered read ids) : ∃ v, reindex read ids = some v := by
  have all (i : Fin ids.length) : (denseRow read ids i).isSome := by
    obtain ⟨r,hit,priorAll⟩ := earlier i
    obtain ⟨d,hd⟩ := row_defined _ priorAll
    simp [denseRow,hit,hd]
  exact ⟨_,dite_eq_left all⟩

theorem physical_row (ok : reindex read ids = some v) (i : Fin ids.length) :
    read ids[i.val] = some (mapRow (fun j => ids[(widen i j).val]) (v.row i)) := by
  unfold reindex at ok
  split at ok
  · rename_i all
    cases ok
    cases h : read ids[i.val] with
    | none => have := all i; simp [denseRow,h] at this
    | some r =>
      have found : visitRow (prior ids i) r = some ((denseRow read ids i).get (all i)) := by
        simp [denseRow,h]
      exact congrArg some (row_maps _ found).symm
  · contradiction

-- A finite physical reading follows full handles and constructor slots.
-- Reading the same row in multiple positions of a tree is permitted.
inductive Reads (read : Reader) : Key → Tree → Prop where
  | var : read h = some (.variable i) → Reads read h (.var i)
  | const : read h = some (.constant i) → Reads read h (.const i)
  | univ : read h = some (.sort l) → Reads read h (.univ l)
  | pi : read h = some (.pi a b) → Reads read a A → Reads read b B → Reads read h (.pi A B)
  | lam : read h = some (.lambda a b) → Reads read a A → Reads read b B → Reads read h (.lam A B)
  | app : read h = some (.apply a b) → Reads read a A → Reads read b B → Reads read h (.app A B)

namespace Reader

def Keeps (earlier later : Reader) :=
  ∀ h row, earlier h = some row → later h = some row

theorem rows_kept {old new : List (Key × TermRow Key)} (pre : new.take old.length = old) :
    Keeps (fun k => old.lookup k) (fun k => new.lookup k) := by
  intro k row h
  rw [← List.take_append_drop old.length new, pre]
  simp [List.lookup_append, h]

theorem retain (keep : Keeps earlier later) (typed : Reads earlier h t) : Reads later h t := by
  induction typed with
  | var r => exact .var (keep _ _ r)
  | const r => exact .const (keep _ _ r)
  | univ r => exact .univ (keep _ _ r)
  | pi r _ _ i j => exact .pi (keep _ _ r) i j
  | lam r _ _ i j => exact .lam (keep _ _ r) i j
  | app r _ _ i j => exact .app (keep _ _ r) i j

end Reader

theorem unique_read (a : Reads read h x) (b : Reads read h y) : x = y := by
  induction a generalizing y <;> cases b <;> simp_all <;> constructor <;> solve_by_elim

theorem view_reads (ok : reindex read ids = some v) (ds : List (DeclRow (Fin ids.length)))
    (i : Fin ids.length) : Reads read ids[i.val] (treeAt (v.graph ds) i) := by
  rw [treeAt]
  have phys := physical_row ok i
  cases row : v.row i with
  | «variable» _ | constant _ | sort _ =>
    simp only [row,mapRow] at *
    first | exact .var phys | exact .const phys | exact .univ phys
  | pi a b | lambda a b | apply a b =>
    have left := view_reads ok ds (widen i a)
    have right := view_reads ok ds (widen i b)
    simp only [View.graph,row,mapRow] at *
    first | exact .pi phys left right | exact .lam phys left right | exact .app phys left right
termination_by i.val
decreasing_by all_goals first | exact a.isLt | exact b.isLt

theorem physical_readback (ok : reindex read ids = some v) (ds : List (DeclRow (Fin ids.length)))
    (i : Fin ids.length) (t : Tm n) :
    Reads read ids[i.val] (erase t) ↔ readTerm (v.graph ds) ids.length n i = some t := by
  rw [graph_readback (v.graph ds) i t]
  have root := view_reads ok ds i
  exact ⟨fun physical => unique_read root physical,fun eq => eq ▸ root⟩

theorem ordered_readback (order : Ordered read ids) (ds : List (DeclRow (Fin ids.length))) :
    ∃ v : View ids, reindex read ids = some v ∧
      ∀ (i : Fin ids.length) (n : Nat) (t : Tm n),
        Reads read ids[i.val] (erase t) ↔ readTerm (v.graph ds) ids.length n i = some t := by
  obtain ⟨v,ok⟩ := ordered_reindexes order
  exact ⟨v,ok,fun i _ t => physical_readback ok ds i t⟩

#print axioms ordered_readback
#print axioms physical_readback
end Omega.Strengthening.Runtime
