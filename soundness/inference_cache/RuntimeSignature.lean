import RuntimeJudgment

namespace Omega.Strengthening.Runtime
open ArenaGrants StoredGraph

-- Ordinary inference reads the declaration ordinal, sort arity and optional
-- definition body from its signature. Other declaration kinds have extra rules.
structure DeclarationEntry where
  ordinary : Bool
  levelArity : Nat
  type : Key
  body : Option Key
  deriving DecidableEq

def numberDecl (ids : List Key) (entry : DeclarationEntry) : Option (DeclRow (Fin ids.length)) := do
  if !entry.ordinary || entry.levelArity != 0 then none else
    let ty ← rank ids entry.type
    match entry.body with
    | none => some ⟨ty,none⟩
    | some h => return ⟨ty,some (← rank ids h)⟩

def DeclReads (read : Reader) (entry : DeclarationEntry) (d : Decl) : Prop :=
  entry.ordinary = true ∧ entry.levelArity = 0 ∧ Reads read entry.type (erase d.ty) ∧
    match entry.body,d.body with
    | none,none => True
    | some h,some b => Reads read h (erase b)
    | _,_ => False

variable {read : Reader} {ids : List Key} {v : View ids}

theorem numberDecl_fields (numbered : numberDecl ids entry = some r) :
    entry.ordinary = true ∧ entry.levelArity = 0 ∧ ids[r.type.val] = entry.type ∧
      r.body.map (fun i => ids[i.val]) = entry.body := by
  unfold numberDecl at numbered
  split at numbered
  · contradiction
  · rename_i gate
    simp at gate
    obtain ⟨kind,arity⟩ := gate
    cases ty : rank ids entry.type <;> simp [ty] at numbered
    cases hb : entry.body with
    | none =>
      simp [hb] at numbered; subst r
      exact ⟨kind,arity,rank_sound ty,rfl⟩
    | some b =>
      simp [hb,Option.bind_eq_some_iff] at numbered
      obtain ⟨_,hit,rfl⟩ := numbered
      exact ⟨kind,arity,rank_sound ty,congrArg some (rank_sound hit)⟩

theorem declaration_readback (ok : reindex read ids = some v) (ds)
    (entry : DeclarationEntry) (numbered : numberDecl ids entry = some r) (d : Decl) :
    readDecl (v.graph ds) r = some d ↔ DeclReads read entry d := by
  obtain ⟨kind,arity,ty,body⟩ := numberDecl_fields numbered
  cases d with | mk A b =>
    cases r with | mk h k =>
      rw [decl_exact]
      simp only at ty body
      have exactReading (j : Fin ids.length) (t : Tm 0) :
          Stored (StoredGraph.get (v.graph ds)) j t ↔ Reads read ids[j.val] (erase t) :=
        (read_exact (g := v.graph ds)).symm.trans (physical_readback ok ds j t).symm
      unfold DeclReads DeclStored
      rw [← ty,← body]
      cases k <;> cases b <;> simp [kind,arity,exactReading]

-- The complete ordered physical table is translated in one pass. An unreadable
-- declaration fails the projection even when the particular term never names it.
def projectDeclarations (v : View ids) (actual : List DeclarationEntry) :
    Option (List (DeclRow (Fin ids.length))) := do
  let ds ← actual.mapM (numberDecl ids)
  if allRead (v.graph ds) then some ds else none

private theorem row_at {xs : List α} {ys : List β} (f : α → Option β) (mapped : xs.mapM f = some ys) (i : Nat) :
    (xs[i]?).bind f = ys[i]? := by
  induction xs generalizing ys i with
  | nil => simp at mapped; subst ys; rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at mapped
    obtain ⟨_,hx,_,tail,rfl⟩ := mapped
    cases i <;> simp [hx,ih tail]

theorem projected_declarations {actual : List DeclarationEntry} (ok : projectDeclarations v actual = some ds) :
    actual.mapM (numberDecl ids) = some ds ∧ allRead (v.graph ds) = true := by
  unfold projectDeclarations at ok
  cases h : actual.mapM (numberDecl ids) <;> simp [h] at ok
  obtain ⟨checked,rfl⟩ := ok
  exact ⟨rfl,checked⟩

private theorem map_length {f : α → Option β} {xs : List α} {ys : List β} (mapped : xs.mapM f = some ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => simp at mapped; simp [mapped]
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at mapped
    obtain ⟨_,_,_,tail,rfl⟩ := mapped
    simp [ih tail]

theorem projected_entry {i : Nat} {e : DeclarationEntry} (packed : projectDeclarations v actual = some ds) (hit : actual[i]? = some e) :
    ∃ r : DeclRow (Fin ids.length), ds[i]? = some r ∧ ids[r.type.val] = e.type := by
  obtain ⟨mapped,_⟩ := projected_declarations packed
  have slot := row_at _ mapped i
  have inRange : i < ds.length := by
    rw [← map_length mapped]
    exact List.getElem?_eq_some_iff.mp hit |>.choose
  rw [hit,List.getElem?_eq_getElem inRange] at slot
  exact ⟨ds[i],List.getElem?_eq_getElem inRange,(numberDecl_fields slot).2.2.1⟩

theorem signature_readback (ok : reindex read ids = some v) (actual : List DeclarationEntry)
    (numbered : projectDeclarations v actual = some ds) (i : Nat) (d : Decl) :
    signature (v.graph ds) i = some d ↔
      ∃ entry, actual[i]? = some entry ∧ DeclReads read entry d := by
  have m := (projected_declarations numbered).1
  have slot := row_at _ m i
  have len := map_length m
  cases e : actual[i]? with
  | none => rw [e] at slot; change none = ds[i]? at slot; simp [signature,rows,← slot]
  | some record =>
    have bound : i < ds.length := by
      rw [← len]; by_cases hi : i < actual.length
      · exact hi
      · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at e
    rw [List.getElem?_eq_getElem bound,e,Option.bind_some] at slot
    simp [signature,rows,List.getElem?_eq_getElem bound,declaration_readback ok ds record slot d]

theorem physical_declaration (ok : reindex read ids = some v)
    (numbered : projectDeclarations v actual = some ds) (hit : actual[i]? = some entry) :
    ∃ d, signature (v.graph ds) i = some d ∧ DeclReads read entry d := by
  have ⟨m,formed⟩ := projected_declarations numbered
  have inRange : i < actual.length := by
    by_cases h : i < actual.length
    · exact h
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)] at hit
  have bound : i < ds.length := (map_length m) ▸ inRange
  have total := List.all_eq_true.mp formed ds[i] (List.getElem_mem bound)
  obtain ⟨d,readD⟩ := Option.isSome_iff_exists.mp total
  have found : signature (v.graph ds) i = some d := by
    simpa [signature,rows,List.getElem?_eq_getElem bound] using readD
  obtain ⟨src,hs,physical⟩ := (signature_readback ok actual numbered i d).mp found
  rw [hit] at hs; cases hs
  exact ⟨d,found,physical⟩

private theorem erase_same (t : Tm m) (r : Ren m n) (same : ∀ i, (r i).val = i.val) :
    erase (ren r t) = erase t := by
  induction t generalizing n with
  | var => simp [ren,erase,same]
  | const | univ => rfl
  | app _ _ ih jh => simp [ren,erase,ih r same,jh r same]
  | pi _ _ ih jh | lam _ _ ih jh =>
    have lifted : ∀ j, ((upR r) j).val = j.val := Fin.cases rfl (fun j => congrArg Nat.succ (same j))
    simp [ren,erase,ih r same,jh (upR r) lifted]

theorem erase_weaken (t : Tm 0) : erase (weaken t : Tm n) = erase t :=
  erase_same t Fin.elim0 (fun i => i.elim0)

-- The producer of a monomorphic name returns a handle for its declaration's
-- type. Looking up that physical declaration determines the synthesis rule
-- at every local depth, including when the declaration is a definition.
theorem named_result (ok : reindex read ids = some v) (numbered : projectDeclarations v actual = some ds)
    (hit : actual[i]? = some entry) (name : Reads read h (.const i)) (ctx : CacheScope.Session.Locals)
    (returned : ∀ x, Reads read entry.type x → Reads read k x) :
    PhysicalTyping read (signature (v.graph ds)) ctx h k := by
  obtain ⟨d,found,_,_,ty,_⟩ := physical_declaration ok numbered hit
  refine ⟨.const i,weaken d.ty,name,?_,.const found⟩
  rw [erase_weaken]
  exact returned _ ty

open CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow.Compiled (program)

-- Checking a lambda can return success without allocating a handle for its inferred Pi.
-- The judgment still identifies the two physical roots used by the grant walk.
def CheckedHandles (read : Reader) (sig : Sig) (w goal : Key) : Prop :=
  ∃ t T : Tm 0, Reads read w (erase t) ∧ Reads read goal (erase T) ∧ Checks sig .empty t T

theorem authorized_checked_handles (ok : reindex read ids = some v) (actual : List DeclarationEntry)
    (declarations : projectDeclarations v actual = some ds)
    (wf : GoodSig (signature (v.graph ds))) (h e : Fin ids.length) (T : Tm 0)
    (requested : Reads read ids[e.val] (erase T))
    (result : CheckedHandles read (signature (v.graph ds)) ids[h.val] ids[e.val])
    (walk : Report (StoredGraph.get (v.graph ds)) (rows (v.graph ds)) (heapRoots [] h e) found)
    (grants : List Nat) (policy : found.all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧
      ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
        ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  obtain ⟨t,A,termRead,typeRead,judgment⟩ := result
  have eq : A = T := Option.some.inj (((scope_exact 0 _ A).mpr rfl).symm.trans
    ((scope_exact 0 _ T).mpr (unique_read typeRead requested)))
  subst A
  obtain ⟨allowed,good,_,checked,perm⟩ := grants_preserve_judgment wf GoodCtx.empty judgment
    (signature_agrees (projected_declarations declarations).2) Paired.nil
    (read_exact.mp ((physical_readback ok ds h t).mp termRead))
    (read_exact.mp ((physical_readback ok ds e T).mp requested)) walk policy
  exact ⟨t,termRead,allowed,good,checked,perm⟩

-- A successful ordinary certificate may infer a different representation of
-- the submitted goal. The final comparison justifies that change. The grant
-- walk starts from precisely the submitted witness and requested type.
theorem authorized_physical_typing (ok : reindex read ids = some v) (actual : List DeclarationEntry)
    (declarations : projectDeclarations v actual = some ds)
    (wf : GoodSig (signature (v.graph ds))) (h e : Fin ids.length) (I T : Tm 0)
    (inferred : Reads read k (erase I)) (requested : Reads read ids[e.val] (erase T))
    (comparison : Conv (signature (v.graph ds)) I T)
    (q : Request Locals Key) (subject : q.term = ids[h.val]) (atRoot : q.context = ⟨0,.empty⟩)
    (typed : PhysicalTyping read (signature (v.graph ds)) q.context q.term k)
    (walk : Report (StoredGraph.get (v.graph ds)) (rows (v.graph ds)) (heapRoots [] h e) found)
    (grants : List Nat) (policy : found.all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read q.term (erase t) ∧
      ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
        ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  rw [atRoot] at typed
  change ∃ t A : Tm 0, Reads read q.term (erase t) ∧ Reads read k (erase A) ∧ Synth _ .empty t A at typed
  obtain ⟨t,A,it,rt,der⟩ := typed
  have eq : A = I := Option.some.inj (((scope_exact 0 _ A).mpr rfl).symm.trans
    ((scope_exact 0 _ I).mpr (unique_read rt inferred)))
  subst A
  rw [subject] at it ⊢
  exact authorized_checked_handles ok actual declarations wf h e T requested
    ⟨t,T,it,requested,I,der,comparison⟩ walk grants policy

theorem authorized_physical_result (ok : reindex read ids = some v) (actual : List DeclarationEntry)
    (declarations : projectDeclarations v actual = some ds)
    (wf : GoodSig (signature (v.graph ds))) (h e : Fin ids.length) (I T : Tm 0)
    (inferred : Reads read k (erase I)) (requested : Reads read ids[e.val] (erase T))
    (comparison : Conv (signature (v.graph ds)) I T)
    (q : Request Locals Key) (subject : q.term = ids[h.val]) (atRoot : q.context = ⟨0,.empty⟩)
    (wanted : RecordedRequest v ds limit scopes q)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (fresh : ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧
      RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child)
    (walk : Report (StoredGraph.get (v.graph ds)) (rows (v.graph ds)) (heapRoots [] h e) found)
    (grants : List Nat) (policy : found.all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read q.term (erase t) ∧
      ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
        ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  exact authorized_physical_typing ok actual declarations wf h e I T inferred requested comparison
    q subject atRoot (arena_handle_return ok past wanted run fresh) walk grants policy

#print axioms authorized_physical_result
#print axioms named_result
#print axioms declaration_readback
#print axioms signature_readback
end Omega.Strengthening.Runtime
