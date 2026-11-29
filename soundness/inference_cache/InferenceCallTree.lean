import FiniteScopeReplay

namespace Omega.Strengthening.Runtime.RecursiveInference.InferenceCallTree
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference Omega.DriverFlow.Handles

abbrev State (σ : Type) := Nat × (σ × Table Key)

structure Receipt (n : Nat) (σ : Type) where
  bindings : List (Fin n)
  term : Key
  initial : State σ
  returned : Key
  final : State σ

def Receipt.Runs (r : Receipt n σ) (f : Child n (σ × Table Key)) : Prop :=
  f r.bindings r.term r.initial = some (r.returned, r.final)

inductive Tree (n : Nat) (σ : Type) where
  | node (receipt : Receipt n σ) (count : Nat) (children : Fin count → Tree n σ)

def Tree.root : Tree n σ → Receipt n σ
  | .node r _ _ => r

private def highest : {count : Nat} → (Fin count → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f 0) (highest (fun i => f i.succ))

private theorem highest_le {count} {f : Fin count → Nat} {d : Nat} (all : ∀ i, f i ≤ d) :
    highest f ≤ d := by
  induction count with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.max_le.mpr ⟨all 0, ih (fun i => all i.succ)⟩

private theorem le_highest {count} {f : Fin count → Nat} (i : Fin count) : f i ≤ highest f := by
  induction count with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (Nat.le_max_left _ _) (fun j => ?_) i
    exact Nat.le_trans (ih (f := fun x => f x.succ) j) (Nat.le_max_right _ _)

def Tree.height : Tree n σ → Nat
  | .node _ _ children => (highest (fun i => (children i).height)).succ

theorem Tree.height_node_le {r : Receipt n σ} {count d} {children : Fin count → Tree n σ}
    (all : ∀ i, (children i).height ≤ d) : (Tree.node r count children).height ≤ d+1 :=
  Nat.succ_le_succ (highest_le all)

@[simp] theorem Tree.height_leaf (r : Receipt n σ) (children : Fin 0 → Tree n σ) :
    (Tree.node r 0 children).height = 1 := rfl

-- A single scheduler activation has the same cache scope check and result
-- disposition as scopeReplay. Only its recursive callback is supplied.
def step (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations (σ × Table Key)) (cache : LeafCache.Primitives (Nat × σ))
    (seen : ScopeLookup) (child : Child ids.length (σ × Table Key)) :
    Child ids.length (σ × Table Key) := fun hs h st => do
  let r ← cachedStep read ids pre ops cache child hs h st
  guard (cache.required h (st.1, st.2.1) == some 0 || seen (hs.map (fun i => ids[i.val])) r.scope)
  match r.event with
  | .hit k | .stored k => return (k,r.heap.1,r.heap.2,r.table)
  | .refused _ => none

variable {read : Reader} {ids : List Key} {pre : List DeclarationEntry}
  {ops : Operations (σ × Table Key)} {cache : LeafCache.Primitives (Nat × σ)} {seen : ScopeLookup}

theorem replay_succ (d : Nat) :
    scopeReplay read ids pre ops cache seen (d+1) =
      step read ids pre ops cache seen (scopeReplay read ids pre ops cache seen d) := rfl

private theorem step_extends {old newChild : Child ids.length (σ × Table Key)}
    (extend : ∀ {hs h s k t}, old hs h s = some (k,t) → newChild hs h s = some (k,t))
    {r : Receipt ids.length σ} (ran : r.Runs (step read ids pre ops cache seen old)) :
    r.Runs (step read ids pre ops cache seen newChild) := by
  obtain ⟨result, computed, tail⟩ := Option.bind_eq_some_iff.mp ran
  exact Option.bind_eq_some_iff.mpr ⟨result, cached_extends extend computed, tail⟩

-- The quantifier lets a fixture rewrite each concrete child call with its
-- returned key and state, even when the cache table is function-valued.
inductive Valid (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations (σ × Table Key)) (cache : LeafCache.Primitives (Nat × σ))
    (seen : ScopeLookup) : Tree ids.length σ → Prop where
  | node {r : Receipt ids.length σ} {count} {children : Fin count → Tree ids.length σ}
      (valid : ∀ i, Valid read ids pre ops cache seen (children i))
      (ran : ∀ child, (∀ i, (children i).root.Runs child) →
        r.Runs (step read ids pre ops cache seen child)) :
      Valid read ids pre ops cache seen (.node r count children)

theorem Valid.replaysAt {tree : Tree ids.length σ} (valid : Valid read ids pre ops cache seen tree)
    {depth} (enough : tree.height ≤ depth) :
    tree.root.Runs (scopeReplay read ids pre ops cache seen depth) := by
  induction valid generalizing depth with
  | @node r count children _ ran ih =>
    cases depth with
    | zero => exact False.elim (Nat.not_succ_le_zero _ enough)
    | succ d =>
      apply ran
      intro i
      apply ih i
      exact Nat.le_trans (le_highest (f := fun j => (children j).height) i)
        (Nat.le_of_succ_le_succ enough)

theorem Valid.replays {tree : Tree ids.length σ} (valid : Valid read ids pre ops cache seen tree) :
    tree.root.Runs (scopeReplay read ids pre ops cache seen tree.height) :=
  valid.replaysAt (Nat.le_refl _)

-- Receipt lookup tests the whole input, including budget, physical heap
-- and the complete incoming memo table. Equality of abstract heaps and
-- functions is a logical test; the scheduler and height remain executable.
def Receipt.Matches (r : Receipt n σ) (hs : List (Fin n)) (h : Key) (s : State σ) : Prop :=
  r.bindings = hs ∧ r.term = h ∧ r.initial = s

noncomputable def oracle (children : Fin count → Tree n σ) : Child n (σ × Table Key) :=
  fun hs h s => by
    classical
    exact if found : ∃ i, (children i).root.Matches hs h s then
      some ((children found.choose).root.returned, (children found.choose).root.final)
    else none

theorem oracle_returns {children : Fin count → Tree n σ} {hs h s k t}
    (response : oracle children hs h s = some (k,t)) :
    ∃ i, (children i).root.Matches hs h s ∧
      (children i).root.returned = k ∧ (children i).root.final = t := by
  classical
  unfold oracle at response
  split at response
  next found =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj response)
    exact ⟨found.choose, found.choose_spec, rfl, rfl⟩
  next => contradiction

theorem Valid.ofOracle {r : Receipt ids.length σ} {count} {children : Fin count → Tree ids.length σ}
    (valid : ∀ i, Valid read ids pre ops cache seen (children i))
    (ran : r.Runs (step read ids pre ops cache seen (oracle children))) :
    Valid read ids pre ops cache seen (.node r count children) := by
  refine .node valid (fun child agree => step_extends (fun response => ?_) ran)
  obtain ⟨i,⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := oracle_returns response
  exact agree i

-- Repeated calls with the same input cannot disagree about their result.
-- Replay both at a common depth before comparing their returned states.
theorem Valid.sameReturn {a b : Tree ids.length σ} (va : Valid read ids pre ops cache seen a)
    (vb : Valid read ids pre ops cache seen b)
    (same : a.root.Matches b.root.bindings b.root.term b.root.initial) :
    (a.root.returned,a.root.final) = (b.root.returned,b.root.final) := by
  have x := va.replaysAt (Nat.le_max_left a.height b.height)
  have y := vb.replaysAt (Nat.le_max_right a.height b.height)
  obtain ⟨hs,h,s⟩ := same
  unfold Receipt.Runs at x y
  rw [hs,h,s] at x
  exact Option.some.inj (x.symm.trans y)

theorem oracle_agrees {count} {children : Fin count → Tree ids.length σ}
    (valid : ∀ i, Valid read ids pre ops cache seen (children i)) (i : Fin count) :
    (children i).root.Runs (oracle children) := by
  classical
  unfold Receipt.Runs oracle
  split
  next found =>
    exact congrArg some ((valid found.choose).sameReturn (valid i) found.choose_spec)
  next absent => exact False.elim (absent ⟨i,rfl,rfl,rfl⟩)

theorem valid_iff_oracle {r : Receipt ids.length σ} {count} {children : Fin count → Tree ids.length σ} :
    Valid read ids pre ops cache seen (.node r count children) ↔
      (∀ i, Valid read ids pre ops cache seen (children i)) ∧
      r.Runs (step read ids pre ops cache seen (oracle children)) := by
  constructor
  · intro complete
    cases complete with
    | node valid ran => exact ⟨valid, ran (oracle children) (oracle_agrees valid)⟩
  · rintro ⟨valid,ran⟩
    exact Valid.ofOracle valid ran

-- Build children from the successful callbacks taken by this scheduler step.
-- Each child supplies its own complete tree by induction on the original
-- replay bound. The resulting tree has no stored depth parameter.
theorem exists_tree (depth : Nat) {r : Receipt ids.length σ}
    (done : r.Runs (scopeReplay read ids pre ops cache seen depth)) :
    ∃ tree, tree.root = r ∧ Valid read ids pre ops cache seen tree ∧ tree.height ≤ depth := by
  induction depth generalizing r with
  | zero => contradiction
  | succ depth ih =>
    let old := scopeReplay read ids pre ops cache seen depth
    let Subtree := { t : Tree ids.length σ // Valid read ids pre ops cache seen t ∧ t.height ≤ depth }
    let accepts := fun (child : Child ids.length (σ × Table Key)) (sub : Subtree) => sub.val.root.Runs child
    have calls : FiniteCallSupport.AtChild accepts old old id := by
      intro hs h st k next actual
      let request : Receipt ids.length σ := ⟨hs,h,st,k,next⟩
      obtain ⟨t,root,valid,bound⟩ := ih (r := request) actual
      let sub : Subtree := ⟨t,valid,bound⟩
      refine ⟨[sub],?_,?_⟩
      · intro s member
        obtain rfl := List.mem_singleton.mp member
        change t.root.Runs old
        rwa [root]
      · intro child admitted
        have correct := admitted sub (by simp)
        change t.root.Runs child at correct
        rwa [root] at correct
    obtain ⟨raw,ran,finish⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨subs,_,sufficient⟩ := FiniteCallSupport.cached_support calls ran
    let children := fun (i : Fin subs.length) => (subs.get i).val
    refine ⟨.node r subs.length children,rfl,
      .node (fun i => (subs.get i).property.1) ?_,
      Tree.height_node_le (fun i => (subs.get i).property.2)⟩
    intro child agree
    apply Option.bind_eq_some_iff.mpr
    refine ⟨raw,sufficient child ?_,finish⟩
    intro s member
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp member
    exact eq ▸ agree i

theorem replay_iff_tree (depth : Nat) (r : Receipt ids.length σ) :
    r.Runs (scopeReplay read ids pre ops cache seen depth) ↔
    ∃ tree, tree.root = r ∧ Valid read ids pre ops cache seen tree ∧ tree.height ≤ depth := by
  constructor
  · exact exists_tree depth
  · rintro ⟨tree,rfl,valid,bound⟩
    exact valid.replaysAt bound

#print axioms Valid.replaysAt
#print axioms Valid.replays
#print axioms oracle_returns
#print axioms Valid.ofOracle
#print axioms Valid.sameReturn
#print axioms valid_iff_oracle
#print axioms exists_tree
#print axioms replay_iff_tree
end Omega.Strengthening.Runtime.RecursiveInference.InferenceCallTree
