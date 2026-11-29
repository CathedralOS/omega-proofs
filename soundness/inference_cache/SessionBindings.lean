import SessionCache

namespace Omega.Strengthening.CacheScope.Session
open ArenaGrants StoredGraph Omega.DriverFlow.Handles
open Omega.DriverFlow.Compiled (program)

private def addBinding (g : Graph) (prefixCtx : Locals) (h : Fin g.size) : Option Locals := do
  let A ← readTerm g g.size prefixCtx.depth h
  return ⟨prefixCtx.depth+1,.ext prefixCtx.ctx A⟩

def readBindings (g : Graph) (handles : List (Fin g.size)) : Option Locals :=
  handles.foldlM (addBinding g) ⟨0,.empty⟩

theorem read_bindings_snoc (g : Graph) (hs : List (Fin g.size)) (h : Fin g.size) :
    readBindings g (hs ++ [h]) = (do
      let ctx ← readBindings g hs
      let A ← readTerm g g.size ctx.depth h
      return ⟨_,.ext ctx.ctx A⟩) := by
  simp [readBindings, List.foldlM_append, addBinding]

private theorem unpair_last {p : α → β → Prop} (ys : List β)
    (paired : Paired p xs (ys ++ [b])) :
    ∃ front x, xs = front ++ [x] ∧ Paired p front ys ∧ p x b := by
  induction ys generalizing xs with
  | nil =>
    cases paired with
    | cons head tail =>
      cases tail
      exact ⟨[],_,rfl,.nil,head⟩
  | cons y tail ih =>
    cases paired with
    | cons head rest =>
      obtain ⟨front,x,rfl,prefixPairs,last⟩ := ih rest
      exact ⟨_ :: front,x,rfl,.cons head prefixPairs,last⟩

private theorem reconstruct (Γ : Ctx n) (hs : List (Fin g.size))
    (stored : Paired (Represents (StoredGraph.get g)) (hs.map Vertex.term) (ctxNodes Γ)) :
    readBindings g hs = some ⟨n,Γ⟩ := by
  induction Γ generalizing hs with
  | empty =>
    cases hs with
    | nil => rfl
    | cons _ _ => cases stored
  | ext Γ A ih =>
    obtain ⟨front,x,hMap,prior,last⟩ := unpair_last (ctxNodes Γ) stored
    cases hh : hs.reverse with
    | nil =>
      have empty : hs = [] := by simpa using congrArg List.reverse hh
      simp [empty] at hMap
    | cons h back =>
      have rhs : hs = back.reverse ++ [h] := by simpa using congrArg List.reverse hh
      subst hs
      simp only [List.map_append,List.map_cons,List.map_nil] at hMap
      obtain ⟨frontEq,lastEq⟩ := List.append_inj hMap (by simpa using congrArg List.length hMap)
      cases lastEq
      subst front
      cases last with
      | term termRead =>
        have prefixRead := ih _ prior
        change List.foldlM _ _ _ = _ at prefixRead
        simp [readBindings,List.foldlM_append,prefixRead,addBinding,read_exact.mpr termRead]

private theorem bindings_paired {before : List (Fin g.size)} (hs : List (Fin g.size)) (start : Locals)
    (prior : Paired (Represents (StoredGraph.get g)) (before.map Vertex.term) (ctxNodes start.ctx))
    (read : hs.foldlM (addBinding g) start = some result) :
    Paired (Represents (StoredGraph.get g)) ((before ++ hs).map Vertex.term) (ctxNodes result.ctx) := by
  induction hs generalizing before start with
  | nil => cases read; simpa using prior
  | cons h tail ih =>
    cases row : readTerm g g.size start.depth h with
    | none => simp [List.foldlM,addBinding,row] at read
    | some A =>
      simp [List.foldlM_cons,addBinding,row] at read
      have extended := prior.append (Paired.cons (Represents.term (read_exact.mp row)) Paired.nil)
      apply (List.append_assoc ..) ▸ ih (before := before ++ [h]) (start := ⟨_,.ext start.ctx A⟩) ?_ read
      simpa [ctxNodes] using extended

theorem read_bindings_exact (g : Graph) (hs : List (Fin g.size)) (locals : Locals) :
    readBindings g hs = some locals ↔
    Paired (Represents (StoredGraph.get g)) (hs.map Vertex.term) (ctxNodes locals.ctx) := by
  constructor
  · intro read
    exact bindings_paired (before := []) hs ⟨0,.empty⟩ .nil read
  · exact reconstruct locals.ctx hs

-- The path at an interned identifier contains only the suffix introduced
-- after the cache was created. Its initial ordered bindings apply to every hit.
def scopeContexts (g : Graph) (base : List (Fin g.size))
    (paths : Nat → Option (List (Fin g.size))) (i : Nat) : Option Locals := do
  readBindings g (base ++ (← paths i))

def Observed (g : Graph) (limit : Nat) (base : List (Fin g.size))
    (paths : Nat → Option (List (Fin g.size))) (q : Request Locals (Fin g.size)) : Prop :=
  ∃ suffix, Paired (Represents (StoredGraph.get g)) ((base ++ suffix).map Vertex.term) (ctxNodes q.context.ctx) ∧
    q.closed = (graphBound g limit q.term == some 0) ∧
    (q.closed = false → paths q.localScope = some suffix)

theorem observed_scope (ok : Observed g limit base paths q) :
    Seen g limit (scopeContexts g base paths) q := by
  obtain ⟨suffix,rows,flag,path⟩ := ok
  exact ⟨closed_flag_of_exact flag,fun openTerm => by simp [scopeContexts,path openTerm,(read_bindings_exact ..).mpr rows]⟩

theorem inferred_under_stored_bindings (wanted : Observed g limit base paths q)
    (past : History g s limit (scopeContexts g base paths) initial)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (fresh : ∀ w ∈ hist, Observed g limit base paths w.request ∧
      TypedHandles g s w.request.context w.request.term w.child) :
    TypedHandles g s q.context q.term k := by
  apply inferred_result past (observed_scope wanted) run
  intro w hw
  obtain ⟨actual,typing⟩ := fresh w hw
  exact ⟨observed_scope actual,typing⟩

-- The first annotation is closed. The next two refer to prior binders at
-- indices zero and one. Omitting the initial binder or reversing the suffix
-- makes an annotation unbound at the point where it would be read.
private abbrev binderGraph : Graph :=
  ⟨3, fun h => if h.val = 0 then .sort 0 else .variable (h.val-1), []⟩

example :
    let paths : Nat → Option (List (Fin binderGraph.size)) :=
      fun scope => if scope = 0 then some [] else some [1,2]
    ((scopeContexts binderGraph [0] paths 0).map Locals.depth = some 1) ∧
    ((scopeContexts binderGraph [0] paths 1).map Locals.depth = some 3) ∧
    (scopeContexts binderGraph [] paths 1).isNone ∧
    (readBindings binderGraph [0,2,1]).isNone := by decide

#print axioms read_bindings_exact
#print axioms observed_scope
#print axioms inferred_under_stored_bindings
end Omega.Strengthening.CacheScope.Session
