import RuntimeJudgment
import ApplicationMap
import BinderWrites
import ArgumentSynthesis
import ApplicationOperands

namespace Omega.Strengthening.Runtime
open StoredGraph CacheScope.Session ArenaGrants

private theorem shifted_succ (d k i : Nat) :
    shiftedIndex (d+1) k (i+1) = shiftedIndex d k i + 1 := by
  unfold shiftedIndex
  split <;> split <;> omega

private theorem lift_ren (r : Ren m n) (d k : Nat)
    (h : ∀ i, (r i).val = shiftedIndex d k i.val) :
    ∀ i, (upR r i).val = shiftedIndex (d+1) k i.val := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [upR, shiftedIndex]
  · change (r j).val + 1 = shiftedIndex (d+1) k (j.val+1)
    rw [h, shifted_succ]

private theorem binary_congr (f : α → β → γ) (hx : x = x') (hy : y = y') : f x y = f x' y' := by
  cases hx
  cases hy
  rfl

theorem erase_shift (t : Tm m) (r : Ren m n) (d k : Nat)
    (h : ∀ i, (r i).val = shiftedIndex d k i.val) :
    erase (ren r t) = shift d k (erase t) := by
  induction t generalizing n d with
  | var i => exact congrArg Tree.var (h i)
  | const | univ => rfl
  | pi _ _ ia ib => exact binary_congr Tree.pi (ia _ _ h) (ib _ _ (lift_ren r d k h))
  | lam _ _ ia it => exact binary_congr Tree.lam (ia _ _ h) (it _ _ (lift_ren r d k h))
  | app _ _ ifn ia => exact binary_congr Tree.app (ifn _ _ h) (ia _ _ h)

private theorem shift_add (t : Tree) (d k j : Nat) :
    shift d j (shift d k t) = shift d (k+j) t := by
  induction t generalizing d with
  | var i =>
    simp only [shift, shiftedIndex, Tree.var.injEq]
    repeat' split
    all_goals omega
  | const | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [shift, ia, ib]

private theorem shift_zero (t : Tree) (d : Nat) : shift d 0 t = t := by
  induction t generalizing d with
  | var i => simp [shift, shiftedIndex]
  | const | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp [shift, ia, ib]

private theorem replace_succ (d i : Nat) (a : Tree) :
    replaceVar (d+1) a (i+1) = shift 0 1 (replaceVar d a i) := by
  by_cases eq : i = d
  · subst i
    simp [replaceVar, shift_add]
  · by_cases gt : d < i
    · simp [replaceVar, eq, gt, shift, shiftedIndex]
      omega
    · simp [replaceVar, eq, gt, shift, shiftedIndex]

private theorem lift_sub (s : Sub m n) (d : Nat) (a : Tree)
    (h : ∀ i, erase (s i) = replaceVar d a i.val) :
    ∀ i, erase (upS s i) = replaceVar (d+1) a i.val := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Tree.var 0 = replaceVar (d+1) a 0
    unfold replaceVar
    rw [ite_eq_right (Nat.zero_ne_add_one d), ite_eq_right (Nat.not_lt_zero _)]
  · change erase (ren Fin.succ (s j)) = replaceVar (d+1) a (j.val+1)
    have nextIndex (i : Fin n) : i.succ.val = shiftedIndex 0 1 i.val := by
      unfold shiftedIndex
      rw [ite_eq_right (Nat.not_lt_zero _)]
      rfl
    exact (erase_shift (s j) Fin.succ 0 1 nextIndex).trans
      ((congrArg (shift 0 1) (h j)).trans (replace_succ d j.val a).symm)

theorem erase_substitution (t : Tm m) (s : Sub m n) (d : Nat) (a : Tree)
    (h : ∀ i, erase (s i) = replaceVar d a i.val) :
    erase (sub s t) = replace d a (erase t) := by
  induction t generalizing n d with
  | var i => exact h i
  | const | univ => rfl
  | pi _ _ ia ib => exact binary_congr Tree.pi (ia _ _ h) (ib _ _ (lift_sub s d a h))
  | lam _ _ ia it => exact binary_congr Tree.lam (ia _ _ h) (it _ _ (lift_sub s d a h))
  | app _ _ ifn ia => exact binary_congr Tree.app (ifn _ _ h) (ia _ _ h)

theorem erase_plug (a : Tm n) (body : Tm (n+1)) :
    erase (plug a body) = replace 0 (erase a) (erase body) := by
  apply erase_substitution
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [replaceVar, shift_zero]
  · simp [erase, replaceVar]

open Omega.DriverFlow.Application

-- The remapper establishes this equation on unscoped trees on successful
-- return. Its output handle may denote a newly allocated row.
def Replaced (g : Graph) (q : Operands (Fin g.size)) (k : Fin g.size) : Prop :=
  treeAt g k = replace 0 (treeAt g (selectedArgument q)) (treeAt g (selectedBody q))

-- The finite arena is reindexed once for the session. The remapper's
-- postcondition uses physical slot and generation pairs at all three roots.
def PhysicalReplace (read : Reader) (body arg result : Key) : Prop :=
  ∀ B x, Reads read body B → Reads read arg x → Reads read result (replace 0 x B)

theorem replaced_from_heap {read : Reader} {ids : List Key} {v : View ids} (live : reindex read ids = some v)
    (ds : List (DeclRow (Fin ids.length))) (q : Operands (Fin ids.length)) (k : Fin ids.length)
    (run : PhysicalReplace read ids[(selectedBody q).val] ids[(selectedArgument q).val] ids[k.val]) :
    Replaced (v.graph ds) q k :=
  unique_read (view_reads live ds k) (run _ _ (view_reads live ds _) (view_reads live ds _))

theorem read_replaced (q : Operands (Fin g.size)) (h : Replaced g q k)
    (argument : readTerm g g.size n q.argument = some x)
    (body : readTerm g g.size (n+1) q.codomain = some B) :
    readTerm g g.size n k = some (plug x B) := by
  apply (graph_readback ..).mpr
  rw [erase_plug, ← (graph_readback ..).mp argument, ← (graph_readback ..).mp body]
  simpa only [Replaced, selected_body, selected_argument] using h

def GraphReads (g : Graph) (n : Nat) (h : Fin g.size) (t : Tm n) := readTerm g g.size n h = some t

-- Reduction and comparison records refer to the returned child handles.
-- The direct forms consume the same physical Pi and domain handles, so their
-- proofs require no independent reduction or comparison certificate.
inductive Exposure (g : Graph) (s : Sig) (n : Nat) (k head : Fin g.size) : Prop where
  | same : k = head → Exposure g s n k head
  | reduces : GraphReads g n k F → GraphReads g n head P → Steps s F P → Exposure g s n k head

inductive Agreement (g : Graph) (s : Sig) (n : Nat) (a b : Fin g.size) : Prop where
  | same : a = b → Agreement g s n a b
  | reduces : GraphReads g n a A → GraphReads g n b B → Conv s A B → Agreement g s n a b

private theorem read_unique {t T : Tm n} (x : GraphReads g n h t) (y : GraphReads g n h T) : t = T :=
  Option.some.inj (x.symm.trans y)

private theorem agreed (h : Agreement g s n a b) (x : GraphReads g n a A) (y : GraphReads g n b B) :
    Conv s A B := by
  cases h with
  | same eq => subst eq; cases read_unique x y; exact ⟨_,.refl,.refl⟩
  | reduces a b eq => cases read_unique a x; cases read_unique b y; exact eq

-- The physical input is an Apply row, and the exposed function type is a Pi
-- row whose two children supply the saved domain and codomain.
structure Site (g : Graph) (h f head : Fin g.size) (q : Operands (Fin g.size)) : Prop where
  source : get g h = .apply f q.argument
  product : get g head = .pi q.domain q.codomain

private theorem pi_children {P : Tm n} (row : get g head = .pi dom cod)
    (rp : GraphReads g n head P) :
    ∃ A B, P = .pi A B ∧ GraphReads g n dom A ∧ GraphReads g (n+1) cod B := by
  cases read_exact.mp rp with
  | pi r a b => cases r.symm.trans row; exact ⟨_,_,rfl,read_exact.mpr a,read_exact.mpr b⟩
  | var _ r | const r | sort r | lam r _ _ | app r _ _ => simp [row] at r

private theorem exposed_result (rr : GraphReads g n k F) (ev : Exposure g s n k head) :
    ∃ P, GraphReads g n head P ∧ Steps s F P := by
  cases ev with
  | same e => exact ⟨_,e ▸ rr,.refl⟩
  | reduces a b step => exact ⟨_,b,(read_unique a rr) ▸ step⟩

theorem application_write (site : Site g h f head q)
    (function : TypedHandles g s locals f F) (argument : TypedHandles g s locals q.argument q.argumentType)
    (expose : Exposure g s locals.depth F head)
    (compare : Agreement g s locals.depth (compared q).1 (compared q).2)
    (result : Replaced g q k) : TypedHandles g s locals h k := by
  obtain ⟨fn,ft,rf,rF,df⟩ := function
  obtain ⟨x,xt,rx,rC,dx⟩ := argument
  obtain ⟨P,rp,step⟩ := exposed_result rF expose
  obtain ⟨A,B,rfl,ra,rb⟩ := pi_children site.product rp
  refine ⟨.app fn x,plug x B,read_exact.mpr (.app site.source (read_exact.mp rf) (read_exact.mp rx)),
    read_replaced q result rx rb, ?_⟩
  exact .app df step dx (agreed (by simpa only [compared_types] using compare) rC ra)

theorem heap_application_write {read : Reader} {ids : List Key} {v : View ids}
    {q : Operands (Fin ids.length)} {k h f head F : Fin ids.length} (live : reindex read ids = some v)
    (ds : List (DeclRow (Fin ids.length))) (site : Site (v.graph ds) h f head q)
    (fn : TypedHandles (v.graph ds) s locals f F)
    (arg : TypedHandles (v.graph ds) s locals q.argument q.argumentType)
    (expose : Exposure (v.graph ds) s locals.depth F head)
    (compare : Agreement (v.graph ds) s locals.depth (compared q).1 (compared q).2)
    (run : PhysicalReplace read ids[(selectedBody q).val] ids[(selectedArgument q).val] ids[k.val]) :
    TypedHandles (v.graph ds) s locals h k :=
  application_write site fn arg expose compare (replaced_from_heap live ds q k run)

-- Each child may itself be an application, binder or physical leaf.
inductive WriteRead (g : Graph) (maps : Operands (Fin g.size) → Fin g.size → Prop) :
    Locals → Fin g.size → Fin g.size → Prop where
  | leaf : LeafRead g locals h k → WriteRead g maps locals h k
  | pi {locals : Locals} (A : Tm locals.depth) : get g h = .pi a b → GraphReads g locals.depth a A →
      WriteRead g maps locals a x → get g x = .sort i → WriteRead g maps ⟨_,.ext locals.ctx A⟩ b y →
      get g y = .sort j → get g k = .sort (max i j) → WriteRead g maps locals h k
  | lam {locals : Locals} (A : Tm locals.depth) : get g h = .lambda a b → GraphReads g locals.depth a A →
      WriteRead g maps locals a x → get g x = .sort i → WriteRead g maps ⟨_,.ext locals.ctx A⟩ b y →
      get g k = .pi a y → WriteRead g maps locals h k
  | app : Site g h f head q → WriteRead g maps locals f F →
      WriteRead g maps locals q.argument q.argumentType → Exposure g (signature g) locals.depth F head →
      Agreement g (signature g) locals.depth (compared q).1 (compared q).2 → maps q k →
      WriteRead g maps locals h k

theorem typed_write (d : WriteRead g maps locals h k) (mapped : ∀ q k, maps q k → Replaced g q k) :
    TypedHandles g (signature g) locals h k := by
  induction d with
  | leaf h => exact leaf_writer h
  | pi A h a _ i _ j k x y => exact pi_writer A h a x i y j k
  | lam A h a _ i _ k x y => exact lambda_writer A h a x i y k
  | app site _ _ expose compare result fn arg => exact application_write site fn arg expose compare (mapped _ _ result)

open Omega.DriverFlow.Handles Omega.DriverFlow.Compiled in
theorem compiled_application_history (past : History g (signature g) limit scopes initial)
    (wanted : CacheScope.Session.Seen g limit scopes q) (run : Run Omega.DriverFlow.Handles.Compiled.operands program
       ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : ∀ w ∈ hist, CacheScope.Session.Seen g limit scopes w.request ∧
      WriteRead g (Replaced g) w.request.context w.request.term w.child) :
    TypedHandles g (signature g) q.context q.term k := by
  apply inferred_result past wanted run
  intro w hw
  obtain ⟨seen,record⟩ := writes w hw
  exact ⟨seen, typed_write record (fun _ _ p => p)⟩

open Omega.DriverFlow.Handles Omega.DriverFlow.Compiled in
theorem recorded_ordinary_write {read : Reader} {ids : List Key} {v : View ids}
    (live : reindex read ids = some v) (ds : List (DeclRow (Fin ids.length))) {w : Write Locals Key}
    (entry : RecordedRequest v ds limit scopes w.request ∧
      ∃ i j : Fin ids.length, ids[i.val] = w.request.term ∧ ids[j.val] = w.child ∧
        WriteRead (v.graph ds) (fun p z => PhysicalReplace read
          ids[(selectedBody p).val] ids[(selectedArgument p).val] ids[z.val]) w.request.context i j) :
    RecordedRequest v ds limit scopes w.request ∧
      RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child := by
  obtain ⟨seen,i,j,subject,result,record⟩ := entry
  have typed := typed_write record (replaced_from_heap live ds)
  refine ⟨seen,result ▸ List.getElem_mem ..,?_⟩
  rw [← subject,← result]
  exact (physical_typing_iff live ds ..).mpr typed

open Omega.DriverFlow.Handles Omega.DriverFlow.Compiled in
theorem arena_application_return {read : Reader} {ids : List Key} {v : View ids}
    (live : reindex read ids = some v) (ds : List (DeclRow (Fin ids.length)))
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (wanted : RecordedRequest v ds limit scopes q)
    (run : Run Omega.DriverFlow.Handles.Compiled.operands program
      ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧
      ∃ i j : Fin ids.length, ids[i.val] = w.request.term ∧ ids[j.val] = w.child ∧
        WriteRead (v.graph ds) (fun p z => PhysicalReplace read
          ids[(selectedBody p).val] ids[(selectedArgument p).val] ids[z.val]) w.request.context i j) :
    PhysicalTyping read (signature (v.graph ds)) q.context q.term k := by
  exact arena_handle_return live past wanted run (fun w hw => recorded_ordinary_write live ds (writes w hw))

open GlobalTerms ArgumentSynthesis Omega.Dependent Omega.FormationTyping Omega.IndexTyping in
theorem semantic_application_write {fn x F C A : Strengthening.Tm n} {B : Strengthening.Tm (n+1)}
    {Δ : Dependent.Ctx m} {values : Values m} {v : Fin n → Dependent.Tm m}
    (site : Site g h f head q) (rf : GraphReads g n f fn) (rx : GraphReads g n q.argument x)
    (_functionType : GraphReads g n functionType F) (_argumentType : GraphReads g n (compared q).1 C)
    (rp : GraphReads g n head (.pi A B)) (remap : Replaced g q k)
    (world : Realizes u Δ s values) (ctx : Declarative.Formed u Δ)
    (callee : Events s u cfg Δ values (lower values v fn) (lower values v F) start a)
    (expose : Head.run a (lower values v F) [] = some (lower values v (.pi A B),b))
    (arg : Events s u cfg Δ values (lower values v x) (lower values v C) b c)
    (domain : Events s u cfg Δ values (lower values v A) X c d)
    (sort : Head.run d X [] = some (.univ kind l,e))
    (decision : RecursiveDecision.run u cfg.steps cfg.depth cfg.comparison Δ
      (lower values v C) (lower values v A) (.univ kind l) e = some (true,last)) :
    ∃ t T, GraphReads g n h t ∧ GraphReads g n k T ∧
      ArgumentSynthesis.Result u Δ (lower values v t) (lower values v T) := by
  obtain ⟨_,_,eq,_,rFiber⟩ := pi_children site.product rp
  cases eq
  refine ⟨.app fn x,Strengthening.plug x B,read_exact.mpr (.app site.source (read_exact.mp rf) (read_exact.mp rx)),
    read_replaced q remap rx rFiber, ?_⟩
  exact source_application world ctx callee expose arg domain sort decision

#print axioms erase_plug
#print axioms read_replaced
#print axioms replaced_from_heap
#print axioms heap_application_write
#print axioms application_write
#print axioms compiled_application_history
#print axioms arena_application_return
#print axioms semantic_application_write
end Omega.Strengthening.Runtime
