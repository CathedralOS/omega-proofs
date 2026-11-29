import CheckSessionInference
import CheckFormedBound
import CheckFormedReachable
import HeadHistory
import SignatureInvocations

namespace Omega.Strengthening.Runtime.CheckSession
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference RecursiveInference Omega.DriverFlow.Handles
open Omega.DriverFlow

-- Each public check opens a cache. Goal formation, annotations, bodies and
-- comparisons inside that call all use the same heap, budget and table.
structure Session (σ : Type) where
  core : Operations (σ × Table Key)
  cache : LeafCache.Primitives (Nat × σ)
  events : List ScopeSession.Event
  inferenceDepth : Nat

def operations (read : Reader) (pre : List DeclarationEntry) (v : View ids)
    (ds : List (DeclRow (Fin ids.length))) (s : Session σ) :=
  CheckFormedEffects.ops read pre v ds s.core
    (CheckSessionInference.infer read ids pre s.core s.cache s.events s.inferenceDepth)

structure Evidence (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (s : Session σ) where
  limit : Nat
  edges : ScopeHistory.Edges
  scopeIDs : RecordedScopes.replay [] [] [] s.events = some edges
  primitives : Effects read v pre ds s.core
  changes : CacheChanges read v ds limit (ScopeHistory.registry v ds [] edges) s.core s.cache

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {s : Session σ}

abbrev History (e : Evidence read v pre ds s) (st : Nat × σ × Table Key) :=
  PhysicalHistory v ds (signature (v.graph ds)) e.limit (ScopeHistory.registry v ds [] e.edges) read st.2.2

theorem head_preserves (ev : Evidence read v pre ds s) (past : History ev st)
    (done : CheckFormedEffects.head ids read pre s.core.heads st h = some (k,last)) :
    History ev last := by
  have same := HeadMachine.normalizeFinite_preserves (ev.changes.heads st.2.2) rfl done
  unfold History at past ⊢
  rw [same]
  exact past

theorem sort_preserves (ev : Evidence read v pre ds s) (past : History ev st)
    (done : CheckFormedEffects.sort ids read pre s.core.heads st h = some (l,last)) :
    History ev last := by
  obtain ⟨⟨k,mid⟩,head,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases finish
  exact head_preserves ev past head

theorem preserved (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (ev : Evidence read v pre ds s) :
    CheckFormedReachable.Effects read (signature (v.graph ds)) (operations read pre v ds s) (History ev) where
  ordinary := CheckFormedEffects.ordinary live packed ev.primitives
  inferred := fun ctx past done => CheckSessionInference.inferred_recorded live packed ev.scopeIDs ev.primitives ev.changes ctx past done
  sorted := fun _ past done => sort_preserves ev past done
  head := fun _ past done => head_preserves ev past done
  inserted := by
    intro st l k last past done
    change (s.core.leaves.insertSort l st.2).map _ = _ at done
    obtain ⟨⟨k,after⟩,inserted,eq⟩ := Option.map_eq_some_iff.mp done
    cases eq
    have same := ev.changes.allocation (r:=.sort l) inserted
    change PhysicalHistory _ _ _ _ _ _ after.2
    rw [same]
    exact past
  compared := fun _ past done => (ev.changes.comparison past done).history past

theorem checked {Γ : Ctx n} (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (ev : Evidence read v pre ds s) (bound : CheckFormedSound.Bound read xs Γ)
    (past : History ev st)
    (done : CheckFormed.run (operations read pre v ds s) depth xs w goal st = some (.checked ys,last)) :
    CheckFormedSound.Checked read (signature (v.graph ds)) Γ w goal ∧ History ev last :=
  CheckFormedReachable.checked (preserved live packed ev) bound past done

#print axioms preserved
#print axioms checked

abbrev Select (σ : Type) := List DeclarationEntry → Key → Key → (Nat × σ) → Session σ

-- The declaration checker and root receive only the caller's remaining budget
-- and arena. The per-check inference table is discarded exactly at return.
def body (read : Reader) (v : View ids) (selectSession : Select σ)
    (pre : List DeclarationEntry) (arity : Nat) (w goal : Key) (state : Root.ComparisonState σ) :
    Bool × Root.ComparisonState σ :=
  match arity, state, projectDeclarations v pre with
  | 0, some (budget,heap), some ds =>
    let s := selectSession pre w goal (budget,heap)
    match CheckFormed.run (operations read pre v ds s) (ids.idxOf w + 1) [] w goal (budget,heap,fun _ => none) with
    | some (.checked _,left,next,_) => (true,some (left,next))
    | some (.mismatch _ _,left,next,_) => (false,some (left,next))
    | none => (false,none)
  | _,_,_ => (false,none)

-- The selected session records the physical primitive calls for this precise
-- declaration prefix, witness, goal and incoming budget/heap.
def Observed (read : Reader) (v : View ids) (choose : Select σ) :=
  ∀ {pre ds}, projectDeclarations v pre = some ds → ∀ {w goal start finish},
    body read v choose pre 0 w goal (some start) = (true,finish) →
    Nonempty (Evidence read v pre ds (choose pre w goal start))

theorem body_checked (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (observed : Observed read v choose) (done : body read v choose pre 0 w goal st = (true,finish)) :
    CheckedHandles read (signature (v.graph ds)) w goal := by
  cases st with
  | none => simp [body] at done
  | some input =>
    obtain ⟨budget,heap⟩ := input
    obtain ⟨e⟩ := observed packed done
    cases ran : CheckFormed.run (operations read pre v ds (choose pre w goal (budget,heap)))
        (ids.idxOf w + 1) [] w goal (budget,heap,fun _ => none) with
    | none => simp [body,packed,ran] at done
    | some pair =>
      obtain ⟨out,remaining,after,table⟩ := pair
      cases out with
      | mismatch => simp [body,packed,ran] at done
      | checked => exact (checked live packed e CheckFormedSound.Bound.empty PhysicalHistory.empty ran).1

def signatureOperations (read : Reader) (v : View ids) (heads : HeadMachine.Operations σ)
    (calls : SignatureInvocations.Calls σ) (choose : Select σ) :=
  SortCallback.operations read (Root.sortPhases ids read heads (SignatureInvocations.infer read heads calls))
    (body read v choose)

-- Signature checking threads its returned budget and arena straight into the
-- witness check. Grant discovery begins at the two original input handles.
theorem authorized_calls (live : reindex read ids = some v) (decls : projectDeclarations v actual = some ds)
    (heads : HeadMachine.Operations σ) (calls : SignatureInvocations.Calls σ)
    (prim : HeadMachine.PrimitiveReads read heads) (entries : SignatureInvocations.InferenceEvidence read v calls)
    (checkBody : List DeclarationEntry → Nat → Key → Key → Root.ComparisonState σ → Bool × Root.ComparisonState σ)
    (bodies : ∀ {pre ds w goal start finish}, projectDeclarations v pre = some ds →
      checkBody pre 0 w goal start = (true,finish) → CheckedHandles read (signature (v.graph ds)) w goal)
    (signatureRun : SignatureLoop.checkSignature (SortCallback.operations read (Root.sortPhases ids read heads (SignatureInvocations.infer read heads calls)) checkBody) actual start =
      some (.accepted actual middle))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (root : checkBody actual 0 ids[h.val] ids[e.val] middle = (true,finish))
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  have sorts := Root.signature_sorts (v:=v) prim
    (fun packed ok => SignatureInvocations.public_inference live packed prim entries ok)
  have sound := SortCallback.semantic_calls (checkBody:=checkBody) live sorts (@bodies)
  have formed := (SignatureLoop.check_signature_formed live sound signatureRun decls).2
  have result := bodies decls root
  exact authorized_checked_handles live actual decls formed h e T requested result
    ((key_report_iff live decls (heapRoots [] h e)).mp (completed_physical_report walk)) grants policy

theorem authorized (live : reindex read ids = some v) (decls : projectDeclarations v actual = some ds)
    (heads : HeadMachine.Operations σ) (calls : SignatureInvocations.Calls σ)
    (prim : HeadMachine.PrimitiveReads read heads) (entries : SignatureInvocations.InferenceEvidence read v calls)
    (observed : Observed read v choose)
    (signatureRun : SignatureLoop.checkSignature (signatureOperations read v heads calls choose) actual start =
      some (.accepted actual middle))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (root : body read v choose actual 0 ids[h.val] ids[e.val] middle = (true,finish))
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants :=
  authorized_calls live decls heads calls prim entries (body read v choose)
    (fun packed done => body_checked live packed observed done) signatureRun h e T requested root walk grants policy

#print axioms body_checked
#print axioms authorized

#print axioms head_preserves
#print axioms sort_preserves
end Omega.Strengthening.Runtime.CheckSession
