import CachePrimitives

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference Omega.DriverFlow.Handles
open Omega.DriverFlow.RootCheck (Query)

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {limit : Nat} {scopes : Nat → Option Locals}

theorem WritesFrom.trans (first : WritesFrom read v ds limit scopes a b)
    (second : WritesFrom read v ds limit scopes b c) : WritesFrom read v ds limit scopes a c := by
  induction second with
  | same => exact first
  | store _ q k ih => exact .store ih q k

-- The driver's history lists its most recent write first. The induction adds
-- that write after the older ones, retaining the result of repeated keys.
theorem writes_from_run {first last : State Locals Key}
    (run : Run Compiled.operands Omega.DriverFlow.Compiled.program first last hist)
    (checked : ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧
      RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child) :
    WritesFrom read v ds limit scopes first.table last.table := by
  induction run with
  | start => exact .same
  | next prev step ih =>
    cases step with
    | hit | miss | fresh | parent => exact ih checked
    | record =>
      have last := checked _ (List.mem_cons_self ..)
      exact .store (ih (fun w h => checked w (List.mem_cons_of_mem _ h))) last.1 last.2

def Present (G : σ → Prop) : Root.ComparisonState σ → Prop
  | none => False
  | some s => G s.2

structure ComparisonEffects (G : σ → Prop) {ops : Operations σ}
    (e : Effects read v pre ds ops) : Prop where
  infer : ∀ {i ks h k f}, Present G i → e.compared.infer i ks h k f → Present G f
  sort : ∀ {i ks h v l f}, Present G i → e.compared.sort i ks h v (some l) f → Present G f
  insert : ∀ {i l h f}, Present G i → e.compared.insert i l h f → Present G f
  shared : ∀ {ks i h v f}, Present G i → e.sortCall ks i h v = (f,.ok false) → Present G f
  head : ∀ {h fuel s k rem f}, G s →
    HeadMachine.normalizeFinite ids read pre ops.heads h fuel s = some (k,rem,f) → G f

private theorem query_history {G : σ → Prop} {ops : Operations σ} {e : Effects read v pre ds ops}
    (effects : ComparisonEffects G e) {q : Query Key}
    (sorted : e.sortCall ks i q.carrier value = (some (fuel,s),.ok false))
    (start : G s) (reported : Root.compareQuery read pre v ds ops.heads (e.sortCall ks) q value i =
      (some (remaining,last),.ok exit)) : G last := by
  let actions := Root.comparisonOps read pre v ds ops.heads (e.sortCall ks) q.carrier
  change Omega.DriverFlow.CompareProgram.run actions _ _ _ _ _ = _ at reported
  have sort : actions.sort i q.carrier value = (some (fuel,s),.ok false) := sorted
  cases original : Root.equalRows v ds ⟨q.left,q.right,q.carrier⟩ with
  | true =>
    rw [Omega.DriverFlow.CompareProgram.original actions _ _ _ _ _ sort original] at reported
    cases reported
    exact start
  | false =>
    rw [Omega.DriverFlow.CompareProgram.normalized actions _ _ _ _ _ sort original] at reported
    cases left : HeadMachine.normalizeFinite ids read pre ops.heads q.left fuel s with
    | none => simp [actions,Root.comparisonOps,Root.normalizedState,left] at reported
    | some result =>
      obtain ⟨l,rem,m⟩ := result
      cases right : HeadMachine.normalizeFinite ids read pre ops.heads q.right rem m with
      | none => simp [actions,Root.comparisonOps,Root.normalizedState,left,right] at reported
      | some result =>
        obtain ⟨r,after,n⟩ := result
        have keep : G n := effects.head (effects.head start left) right
        cases eq : Root.equalRows v ds ⟨l,r,q.carrier⟩ <;>
          simp [actions,Root.comparisonOps,Root.normalizedState,left,right,eq] at reported <;>
          simp_all

private theorem receipt_history {G : σ → Prop} {ops : Operations σ} {e : Effects read v pre ds ops}
    (effects : ComparisonEffects G e) (depth : Nat) {i ks l r t f} (start : Present G i)
    (receipt : Root.PiReceipt read pre v ds ops.heads e.sortCall e.compared depth i ks l r t true f) :
    Present G f := by
  induction depth generalizing i ks l r t f with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨val,before,b,s,rem,last,exit,infer,sort,query,rest⟩ := receipt
    have g : G last := query_history effects sort (effects.shared (effects.infer start infer) sort) query
    cases exit with
    | complete answer => rw [rest.2]; exact g
    | delegated l r shared =>
      obtain ⟨_,_,_,_,_,_,branches⟩ := rest
      obtain ⟨_,_,dom,_,_,domSort,_,_,domInsert,_,domCmp,_,_,cod,_,_,codSort,_,_,codInsert,codCmp⟩ :=
        (Omega.DriverFlow.PiProgram.accepted _ _).mp branches
      have gd := ih (effects.insert (effects.sort (effects.infer (i:=some (rem,last)) g dom) domSort) domInsert) domCmp
      exact ih (effects.insert (effects.sort (effects.infer gd cod) codSort) codInsert) codCmp

theorem comparison_history {ops : Operations σ} (G : σ → Prop) (e : Effects read v pre ds ops)
    (effects : ComparisonEffects G e) (initial : G st.2)
    (done : ops.compare ks st x d c = some (true,last)) : G last.2 := by
  obtain ⟨depth,receipt⟩ := e.comparison done
  exact receipt_history effects depth (i:=some st) initial receipt

/-- A callback reports the first return to its suspended caller. Its context
    comes from the same physical binder handles as the comparison's query. -/
def InferredInComparison (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (limit : Nat) (scopes : Nat → Option Locals) (s : Nat × (σ × Table Key))
    (ks : List Key) (h k : Key) (f : Root.ComparisonState (σ × Table Key)) : Prop :=
  ∃ last hs, ∃ (q : Request Locals Key), ∃ tail hist, f = some last ∧
    hs.map (fun i : Fin ids.length => ids[i.val]) = ks ∧ readBindings (v.graph ds) hs = some q.context ∧
    q.term = h ∧ Invocation Compiled.operands Omega.DriverFlow.Compiled.program tail q s.2.2
      ⟨.inferred k,tail,last.2.2⟩ hist ∧
    ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧
      RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child

private theorem invocation_run {q : Request Locals Key} (i : Invocation p program tail q initial final hist) :
    Run p program ⟨.infer q,tail,initial⟩ final hist := by
  induction i with
  | start => exact .start
  | next _ _ step ih => exact .next ih step

def KeepsTable (s : Nat × (σ × Table Key)) (f : Root.ComparisonState (σ × Table Key)) : Prop :=
  ∃ last, f = some last ∧ last.2.2 = s.2.2

-- Sort exposure and term insertion have no inference-table operand in Rust.
-- Inference callbacks can add entries, including the fresh carrier's type.
structure ComparisonCallbacks {ops : Operations (σ × Table Key)} (e : Effects read v pre ds ops)
    (limit : Nat) (scopes : Nat → Option Locals) : Prop where
  inferred : ∀ {s ks h k f}, e.compared.infer (some s) ks h k f →
    InferredInComparison read v ds limit scopes s ks h k f
  sorted : ∀ {s ks h k l f}, e.compared.sort (some s) ks h k (some l) f → KeepsTable s f
  inserted : ∀ {s l h f}, e.compared.insert (some s) l h f → KeepsTable s f
  shared : ∀ {s ks h k f}, e.sortCall ks (some s) h k = (f,.ok false) → KeepsTable s f
  heads : ∀ table, HeadMachine.History (fun st => st.2 = table) ops.heads

private theorem kept_present {P : Table Key → Prop} {s : Nat × (σ × Table Key)}
    (past : P s.2.2) (kept : KeepsTable s f) : Present (fun a => P a.2) f := by
  obtain ⟨last,rfl,eq⟩ := kept
  change P last.2.2
  exact eq ▸ past

/-- This conclusion has exactly the type of CacheEffects.comparison. The
    initial table need not be empty. Only inference callbacks supply writes. -/
theorem comparison_writes {ops : Operations (σ × Table Key)} (e : Effects read v pre ds ops)
    (callbacks : ComparisonCallbacks e limit scopes)
    (done : ops.compare ks st x d c = some (true,last)) :
    WritesFrom read v ds limit scopes st.2.2 last.2.2 := by
  let G := fun s : σ × Table Key => WritesFrom read v ds limit scopes st.2.2 s.2
  apply comparison_history G e _ (WritesFrom.same) done
  constructor
  · intro i ks h k f past called
    cases i with
    | none => contradiction
    | some s =>
      obtain ⟨last,_,q,_,hist,rfl,_,_,_,run,valid⟩ := callbacks.inferred called
      exact WritesFrom.trans past (writes_from_run (invocation_run run) valid)
  · intro i ks h k l f past called
    cases i with
    | none => contradiction
    | some s => exact kept_present past (callbacks.sorted called)
  · intro i l h f past called
    cases i with
    | none => contradiction
    | some s => exact kept_present past (callbacks.inserted called)
  · intro ks i h k f past called
    cases i with
    | none => contradiction
    | some s => exact kept_present past (callbacks.shared called)
  · intro h fuel s k rem f past normalized
    have kept : f.2 = s.2 := HeadMachine.normalizeFinite_preserves (G:=fun u : σ × Table Key => u.2 = s.2) (s:=s) (callbacks.heads s.2) rfl normalized
    change WritesFrom read v ds limit scopes st.2.2 f.2
    rw [kept]
    exact past

#print axioms comparison_writes
#print axioms writes_from_run
#print axioms comparison_history
end Omega.Strengthening.Runtime.RecursiveInference
