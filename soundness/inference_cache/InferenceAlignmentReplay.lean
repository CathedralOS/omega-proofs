import CallAlignment
import CheckTranscript

namespace Omega.Strengthening.Runtime.InferenceAlignmentReplay
open ArenaGrants StoredGraph CacheScope.Session
open Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck.CallTrace Omega.DriverFlow.RootCheck.CallNesting
open CallAlignment RecursiveInference RecursiveInference.InferenceCallTree

-- Keep positions in the enclosing forest. Children of a skipped miss are
-- inside its invocation and cannot satisfy a request for the next sibling.
structure Selection (n : Nat) (f : Calls) where
  position : Fin n → Nat
  occurrence : Fin n → Calls
  found : ∀ i, At (position i) (occurrence i) f
  ordered : ∀ i j, i.val < j.val → position i < position j

private def empty (f : Calls) : Selection 0 f :=
  ⟨Fin.elim0,Fin.elim0,(fun i => i.elim0),fun i => i.elim0⟩

private def skip (s : Selection n rest)
    (later : ∀ {i f}, At i f rest → At (i+1) f whole) : Selection n whole :=
  ⟨fun i => s.position i + 1,s.occurrence,fun i => later (s.found i),
    fun i j lt => Nat.succ_lt_succ (s.ordered i j lt)⟩

private def takeHead (s : Selection n rest)
    (later : ∀ {i f}, At i f rest → At (i+1) f whole) : Selection (n+1) whole where
  position := Fin.cases 0 (fun i => s.position i + 1)
  occurrence := Fin.cases whole s.occurrence
  found := Fin.cases .first (fun i => later (s.found i))
  ordered := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      exact Fin.cases (by omega) (fun j _ => Nat.zero_lt_succ _) j
    · intro j
      exact Fin.cases (by intro lt; exact False.elim ((Nat.not_lt_zero _) lt)) (fun j lt =>
        Nat.succ_lt_succ (s.ordered i j (Nat.lt_of_succ_lt_succ lt))) j

private def visit {wanted : Type} (accept : wanted → Calls → Bool) (whole : Calls)
    (later : ∀ {i f}, At i f rest → At (i+1) f whole)
    (searchRest : (n : Nat) → (Fin n → wanted) → Option (Selection n rest)) :
    (n : Nat) → (Fin n → wanted) → Option (Selection n whole)
  | 0,_ => some (empty whole)
  | n+1,requests =>
    if accept (requests 0) whole then
      (searchRest n (fun i => requests i.succ)).map (fun s => takeHead s later)
    else
      (searchRest (n+1) requests).map (fun s => skip s later)

def select (accept : wanted → Calls → Bool) :
    (f : Calls) → (n : Nat) → (Fin n → wanted) → Option (Selection n f)
  | .nil,0,_ => some (empty _)
  | .nil,_+1,_ => none
  | .hit _ _ rest,n,rs => visit accept _ At.afterHit (select accept rest) n rs
  | .miss _ _ rest,n,rs => visit accept _ At.afterMiss (select accept rest) n rs

def sameHandles (bindings : List Key) (h k : Key) : Calls → Bool
  | .nil => false
  | .hit o v _ => o.bindings == bindings && o.request.term == h && v == k
  | .miss r _ _ => r.bindings == bindings && r.request.term == h && r.child == k

def treeMatches (ids : List Key) (t : InferenceCallTree.Tree ids.length σ) : Calls → Bool :=
  sameHandles (t.root.bindings.map (fun i => ids[i.val])) t.root.term t.root.returned

-- This finite conjunction lets concrete executions discharge equality of
-- the original tables by construction even though tables are functions.
def ForAll : (n : Nat) → (Fin n → Prop) → Prop
  | 0,_ => True
  | n+1,P => P 0 ∧ ForAll n (fun i => P i.succ)

theorem ForAll.get (h : ForAll n P) (i : Fin n) : P i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases h.1 (fun i => ih h.2 i) i

def TreeChecks (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (cache : LeafCache.Primitives (Nat × σ)) :
    InferenceCallTree.Tree ids.length σ → Calls → Prop
  | .node r n children,f =>
    match f with
    | .nil => False
    | .hit o k _ => n = 0 ∧ SameCall v ds cache r o k o.initial
    | .miss ret below _ =>
      SameCall v ds cache r ret.toOpening ret.child (put ret.beforeStore ret.request.key ret.child) ∧
      match select (treeMatches ids) below n children with
      | none => False
      | some selected => ForAll n (fun i => TreeChecks v ds cache (children i) (selected.occurrence i))

theorem tree_sound {v : View ids} {ds : List (DeclRow (Fin ids.length))}
    {cache : LeafCache.Primitives (Nat × σ)} {t : InferenceCallTree.Tree ids.length σ} {f : Calls}
    (ok : TreeChecks v ds cache t f) : Aligned v ds cache t f := by
  induction t generalizing f with
  | node r n kids ih =>
    cases f with
    | nil => exact False.elim ok
    | hit o k rest =>
      obtain ⟨rfl,same⟩ := ok
      exact .hit same
    | miss ret below rest =>
      rw [TreeChecks] at ok
      obtain ⟨same,nested⟩ := ok
      cases found : select (treeMatches ids) below n kids with
      | none => simp [found] at nested
      | some s =>
        simp only [found] at nested
        exact .miss same s.position s.ordered s.occurrence s.found (fun i => ih i (nested.get i))

def recordMatches (r : CheckTranscript.Record σ) : Calls → Bool :=
  sameHandles r.bindings r.term r.returned

structure Link (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (ops : Operations (σ × Table Key))
    (cache : LeafCache.Primitives (Nat × σ)) (seen : ScopeLookup)
    (record : CheckTranscript.Record σ) (f : Calls) (t : InferenceCallTree.Tree ids.length σ) : Prop where
  checked : TreeChecks v ds cache t f
  valid : Valid read ids pre ops cache seen t
  ranked : CheckSessionInference.ranks ids record.bindings = some t.root.bindings
  term : t.root.term = record.term
  initial : t.root.initial = record.initial
  returned : t.root.returned = record.returned
  final : t.root.final = record.final

variable {ids : List Key} {read : Reader} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {ops : Operations (σ × Table Key)}
  {cache : LeafCache.Primitives (Nat × σ)} {seen : ScopeLookup}

-- Roots are stored in the same order as the forest. A direct check can skip
-- calls made privately by comparison. The skipped positions stay occupied.
def Links (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (ops : Operations (σ × Table Key))
    (cache : LeafCache.Primitives (Nat × σ)) (seen : ScopeLookup)
    (roots : List (InferenceCallTree.Tree ids.length σ)) (rs : List (CheckTranscript.Record σ))
    (s : Selection rs.length f) : Prop :=
  ForAll rs.length fun i =>
    match roots[s.position i]? with
    | none => False
    | some t => Link read v pre ds ops cache seen rs[i] (s.occurrence i) t

variable {roots : List (InferenceCallTree.Tree ids.length σ)} {rs : List (CheckTranscript.Record σ)}
  {f : Calls} {s : Selection rs.length f}

private def chosen
    (ok : Links read v pre ds ops cache seen roots rs s) (i : Fin rs.length) :
    {t : InferenceCallTree.Tree ids.length σ // Link read v pre ds ops cache seen rs[i] (s.occurrence i) t} := by
  have row := ForAll.get ok i
  cases lookup : roots[s.position i]? with
  | none =>
    simp only [lookup] at row
  | some t =>
    simp only [lookup] at row
    exact ⟨t,row⟩

def call (ok : Links read v pre ds ops cache seen roots rs s)
    (i : Fin rs.length) :
    Call read v pre ds ops cache seen f rs[i].bindings rs[i].term rs[i].initial rs[i].returned rs[i].final :=
  let ⟨t,e⟩ := chosen ok i
  ⟨t,s.occurrence i,s.position i,s.found i,tree_sound e.checked,e.valid,
    e.ranked,e.term,e.initial,e.returned,e.final⟩

theorem call_ordered
    (ok : Links read v pre ds ops cache seen roots rs s) {i j : Fin rs.length} (lt : i.val < j.val) :
    (call ok i).position < (call ok j).position := s.ordered i j lt

#print axioms tree_sound
#print axioms call
#print axioms call_ordered

end Omega.Strengthening.Runtime.InferenceAlignmentReplay
