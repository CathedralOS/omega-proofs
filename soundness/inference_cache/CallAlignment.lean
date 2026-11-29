import CheckSessionInference
import InferenceCallTree
import CallNesting

namespace Omega.Strengthening.Runtime.CallAlignment
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow.RootCheck.CallTrace Omega.DriverFlow.RootCheck.CallNesting
open RecursiveInference.InferenceCallTree

abbrev Calls := Forest Key Locals Key

-- The index counts direct siblings. A child of a nested call cannot occupy
-- the index of the enclosing call's next sibling.
inductive At : Nat → Calls → Calls → Prop where
  | first : At 0 f f
  | afterHit : At i f rest → At (i+1) f (.hit o k rest)
  | afterMiss : At i f rest → At (i+1) f (.miss r children rest)

theorem At.height (atCall : At i f allCalls) : f.height ≤ allCalls.height := by
  induction atCall with
  | first => exact Nat.le_refl _
  | afterHit _ ih | afterMiss _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

structure SameCall (v : View ids) (ds : List (DeclRow (Fin ids.length))) (cache : LeafCache.Primitives (Nat × σ))
    (r : Receipt ids.length σ) (o : Opening Key Locals Key) (k : Key) (after : Table Key) : Prop where
  bindings : r.bindings.map (fun i => ids[i.val]) = o.bindings
  context : readBindings (v.graph ds) r.bindings = some o.request.context
  term : r.term = o.request.term
  selected : LeafCache.request cache o.bindings o.request.context r.term (r.initial.1,r.initial.2.1) = o.request
  initial : r.initial.2.2 = o.initial
  result : r.returned = k
  final : r.final.2.2 = after

-- Calls made inside an opaque primitive such as comparison may add siblings
-- to the journal. Every claimed recursive child occupies its own direct,
-- ordered position in the parent's recorded interval.
inductive Aligned (v : View ids) (ds : List (DeclRow (Fin ids.length))) (cache : LeafCache.Primitives (Nat × σ)) :
    RecursiveInference.InferenceCallTree.Tree ids.length σ → Calls → Prop where
  | hit : SameCall v ds cache r o k o.initial →
      Aligned v ds cache (.node r 0 children) (.hit o k rest)
  | miss {children : Fin count → RecursiveInference.InferenceCallTree.Tree ids.length σ} (same : SameCall v ds cache r stored.toOpening stored.child
      (put stored.beforeStore stored.request.key stored.child))
      (positions : Fin count → Nat)
      (ordered : ∀ i j, i.val < j.val → positions i < positions j)
      (whereFound : Fin count → Calls)
      (found : ∀ i, At (positions i) (whereFound i) journal)
      (childrenMatch : ∀ i, Aligned v ds cache (children i) (whereFound i)) :
      Aligned v ds cache (.node r count children) (.miss stored journal rest)

theorem Aligned.height (matchCalls : Aligned v ds cache t f) : t.height ≤ f.height := by
  induction matchCalls with
  | hit _ => exact Nat.le_trans (by simp) (Nat.le_max_left 1 _)
  | miss _ _ _ _ found _ ih =>
    exact Nat.le_trans (RecursiveInference.InferenceCallTree.Tree.height_node_le (fun i => Nat.le_trans (ih i) (found i).height)) (Nat.le_max_left _ _)


-- The physical heap/budget are checked by the local one-step inference rule.
-- The forest supplies the surrounding table and which invocation may own each child.
structure Call (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (ops : RecursiveInference.Operations (σ × Table Key))
    (cache : LeafCache.Primitives (Nat × σ)) (seen : RecursiveInference.ScopeLookup)
    (f : Calls) (xs : List Key) (h : Key) (st : State σ) (k : Key) (last : State σ) where
  tree : RecursiveInference.InferenceCallTree.Tree ids.length σ
  occurrence : Calls
  position : Nat
  found : At position occurrence f
  aligned : Aligned v ds cache tree occurrence
  valid : RecursiveInference.InferenceCallTree.Valid read ids pre ops cache seen tree
  ranked : CheckSessionInference.ranks ids xs = some tree.root.bindings
  request : tree.root.term = h
  initial : tree.root.initial = st
  returned : tree.root.returned = k
  final : tree.root.final = last

theorem Call.replays {read : Reader} {v : View ids}
    (call : Call read v pre ds ops cache (SessionInference.occurred events) f xs h st k last) :
    CheckSessionInference.infer read ids pre ops cache events f.height st xs h = some (k,last) := by
  have run := call.valid.replaysAt (Nat.le_trans call.aligned.height call.found.height)
  unfold CheckSessionInference.infer
  rw [call.ranked]
  dsimp only [bind,Option.bind]
  simpa only [Receipt.Runs,call.request,call.initial,call.returned,call.final] using run

#print axioms Aligned.height
#print axioms Call.replays
end Omega.Strengthening.Runtime.CallAlignment
