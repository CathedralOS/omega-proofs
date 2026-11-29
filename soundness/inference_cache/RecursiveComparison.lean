import RecursiveHistory
import ComparisonHistory

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {limit : Nat} {scopes : Nat → Option Locals}
  {ops childOps : Operations (σ × Table Key)} {childCache : LeafCache.Primitives (Nat × σ)}

/-- The receipt calls the indicated child driver on the exact term, ordered
    binders, budget, host state and table. The child can return from its own
    cache or make further calls up to its given inference depth. -/
structure RecursiveCallbacks (e : Effects read v pre ds ops) (childOps : Operations (σ × Table Key))
    (childCache : LeafCache.Primitives (Nat × σ)) (depth : Nat) (limit : Nat) (scopes : Nat → Option Locals)
    (seen : ScopeLookup) : Prop where
  inferred : ∀ {s ks h k f}, PhysicalHistory v ds (signature (v.graph ds)) limit scopes read s.2.2 →
    e.compared.infer (some s) ks h k f →
    ∃ xs ctx last, xs.map (fun i : Fin ids.length => ids[i.val]) = ks ∧
      readBindings (v.graph ds) xs = some ctx ∧ f = some last ∧
      scopeReplay read ids pre childOps childCache seen depth xs h s = some (k,last)
  sorted : ∀ {s ks h k l f}, e.compared.sort (some s) ks h k (some l) f → KeepsTable s f
  inserted : ∀ {s l h f}, e.compared.insert (some s) l h f → KeepsTable s f
  shared : ∀ {s ks h k f}, e.sortCall ks (some s) h k = (f,.ok false) → KeepsTable s f
  heads : ∀ table, HeadMachine.History (fun st => st.2 = table) ops.heads

private theorem retain {P : Table Key → Prop} {s : Nat × (σ × Table Key)}
    (before : P s.2.2) (same : KeepsTable s f) : Present (fun a => P a.2) f := by
  obtain ⟨last,rfl,eq⟩ := same
  change P last.2.2
  exact eq ▸ before

/-- Earlier writes establish the input history for the next child. The
    child's separate primitive contracts suffice at its smaller execution
    boundary, including any comparisons that child can itself perform. -/
theorem recursive_comparison_writes (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (e : Effects read v pre ds ops) (ce : Effects read v pre ds childOps)
    (child : CacheChanges read v ds limit scopes childOps childCache)
    (log : ScopeEvidence v ds scopes childCache)
    (callbacks : RecursiveCallbacks e childOps childCache depth limit scopes log.seen)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read st.2.2)
    (done : ops.compare ks st x d c = some (true,last)) : WritesFrom read v ds limit scopes st.2.2 last.2.2 := by
  let G := fun s : σ × Table Key => WritesFrom read v ds limit scopes st.2.2 s.2
  apply comparison_history G e _ WritesFrom.same done
  constructor
  · intro i ks h k f sofar call
    cases i with
    | none => contradiction
    | some s =>
      have earlier : WritesFrom read v ds limit scopes st.2.2 s.2.2 := sofar
      have valid := earlier.history past
      obtain ⟨xs,ctx,last,_,bound,rfl,ran⟩ := callbacks.inferred valid call
      exact earlier.trans (scoped_writes live packed ce child log depth bound valid ran).2
  · intro i ks h k l f g call
    cases i with
    | none => contradiction
    | some _ => exact retain g (callbacks.sorted call)
  · intro i l h f g call
    cases i with
    | none => contradiction
    | some _ => exact retain g (callbacks.inserted call)
  · intro ks i h k f g call
    cases i with
    | none => contradiction
    | some _ => exact retain g (callbacks.shared call)
  · intro h fuel s k remaining f g ran
    have same : f.2 = s.2 := HeadMachine.normalizeFinite_preserves
      (G:=fun s' : σ × Table Key => s'.2 = s.2) (s:=s) (callbacks.heads s.2) rfl ran
    change WritesFrom read v ds limit scopes st.2.2 f.2
    rw [same]
    exact g

#print axioms recursive_comparison_writes
end Omega.Strengthening.Runtime.RecursiveInference
