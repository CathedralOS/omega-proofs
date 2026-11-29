import CheckFormedSound
import RecursiveInference

namespace Omega.Strengthening.Runtime.CheckFormedEffects
open ArenaGrants StoredGraph CacheScope.Session
open Omega.DriverFlow.CheckFormed (Ops Row)
open CheckFormedSound (Bound)

abbrev Infer (σ : Type) := (Nat × σ) → List Key → Key → Option (Key × (Nat × σ))

-- Rust branches on the actual witness or head row. Its variable, constant,
-- literal universe, and application branches do not inspect the row's fields.
def row : TermRow Key → Row Key
  | .variable _ => .var
  | .constant _ => .const
  | .sort _ => .sort
  | .apply _ _ => .app
  | .pi d c => .pi d c
  | .lambda a b => .lam a b

def head (ids : List Key) (read : Reader) (pre : List DeclarationEntry)
    (core : HeadMachine.Operations σ) (st : Nat × σ) (h : Key) :=
  HeadMachine.normalizeFinite ids read pre core h st.1 st.2

-- inferred_sort calls weak-head normalization on the inferred type and
-- inspects its returned row. Return the budget and heap from that same call.
def sort (ids : List Key) (read : Reader) (pre : List DeclarationEntry)
    (core : HeadMachine.Operations σ) (st : Nat × σ) (inferred : Key) :
    Option (Nat × (Nat × σ)) := do
  let (k,after) ← head ids read pre core st inferred
  let l ← SortCallback.readLevel read k
  return (l,after)

def insertSort (leaves : LeafCache.Primitives σ) (st : Nat × σ) (l : Nat) :=
  (leaves.insertSort l st.2).map (fun (k,after) => (k,st.1,after))

def ops (read : Reader) (pre : List DeclarationEntry) (v : View ids)
    (ds : List (DeclRow (Fin ids.length))) (core : RecursiveInference.Operations σ) (infer : Infer σ) :
    Ops (Nat × σ) Key Nat where
  infer := infer
  row := fun _ h => (read h).map row
  head := fun s _ h => head ids read pre core.heads s h
  sort := fun s _ _ k => sort ids read pre core.heads s k
  insert := insertSort core.leaves
  structural := fun _ a d => Root.equalRows v ds ⟨a,d,d⟩
  compare := fun s keys a d carrier => core.compare keys s a d carrier

variable {read : Reader} {pre : List DeclarationEntry} {v : View ids}
  {ds : List (DeclRow (Fin ids.length))} {core : RecursiveInference.Operations σ}
  {infer : Infer σ}

theorem head_reduces {T : Tm n} (live : reindex read ids = some v)
    (packed : projectDeclarations v pre = some ds) (prim : HeadMachine.PrimitiveReads read heads)
    (ran : head ids read pre heads st h = some (k,after)) (original : Reads read h (erase T)) :
    ∃ U, Reads read k (erase U) ∧ Steps (signature (v.graph ds)) T U :=
  HeadReduction.returns_steps live packed (HeadMachine.finite_returned prim ran) original

theorem sort_reduces {T : Tm n} (live : reindex read ids = some v)
    (packed : projectDeclarations v pre = some ds) (prim : HeadMachine.PrimitiveReads read heads)
    (ran : sort ids read pre heads st inferred = some (l,after)) (original : Reads read inferred (erase T)) :
    Steps (signature (v.graph ds)) T (.univ l) := by
  obtain ⟨⟨k,mid⟩,normalized,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨level,found,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases finish
  obtain ⟨U,headRead,reduced⟩ := head_reduces live packed prim normalized original
  have sortRow : read k = some (.sort l) := by
    unfold SortCallback.readLevel at found
    split at found <;> simp_all
  have physical : Reads read k (erase (.univ l : Tm n)) := .univ sortRow
  have eq : U = .univ l :=
    Option.some.inj (((scope_exact n _ U).mpr rfl).symm.trans
      ((scope_exact n _ _).mpr (unique_read headRead physical)))
  exact eq ▸ reduced

theorem insert_read {leaves : LeafCache.Primitives σ}
    (inserted : ∀ {l st k later}, leaves.insertSort l st = some (k,later) → read k = some (.sort l))
    (ran : insertSort leaves st l = some (k,after)) : read k = some (.sort l) := by
  obtain ⟨⟨out,heap⟩,allocated,same⟩ := Option.map_eq_some_iff.mp ran
  cases same
  exact inserted allocated

theorem lambda_row (ran : (read h).map row = some (.lam a b)) : read h = some (.lambda a b) := by
  obtain ⟨r,observed,projected⟩ := Option.map_eq_some_iff.mp ran
  cases r <;> cases projected
  exact observed

theorem pi_row (ran : (read h).map row = some (.pi d c)) : read h = some (.pi d c) := by
  obtain ⟨r,observed,projected⟩ := Option.map_eq_some_iff.mp ran
  cases r <;> cases projected
  exact observed

theorem structural_read (live : reindex read ids = some v)
    (same : Root.equalRows v ds ⟨a,d,d⟩ = true) (right : Reads read d T) :
    Reads read a T := Root.equalRows_read live same right

theorem compared {A D : Tm n} (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (heads : HeadMachine.PrimitiveReads read core.heads)
    {sortCall : List Key → Root.SortCall σ} {calls : Omega.DriverFlow.PiProgram.Calls (Root.ComparisonState σ) Key L}
    (comparison : ∀ {xs st a d c after}, core.compare xs st a d c = some (true,after) →
      ∃ depth, Root.PiReceipt read pre v ds core.heads sortCall calls depth (some st) xs a d c true (some after))
    (ran : core.compare xs st a d c = some (true,after)) (left : Reads read a (erase A)) (right : Reads read d (erase D)) :
    Conv (signature (v.graph ds)) A D := by
  obtain ⟨depth,receipt⟩ := comparison ran
  exact Root.pi_receipt_converts live packed heads receipt left right

-- Inference must already establish the synthesis judgment at its exact
-- physical stack. The comparison receipt can be the result of a recursive
-- Pi comparison. Both callbacks share the normalizer's arena and heap.
theorem effects_of_primitives (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (heads : HeadMachine.PrimitiveReads read core.heads)
    (inserted : ∀ {l st k later}, core.leaves.insertSort l st = some (k,later) → read k = some (.sort l))
    {sortCall : List Key → Root.SortCall σ} {calls : Omega.DriverFlow.PiProgram.Calls (Root.ComparisonState σ) Key L}
    (comparison : ∀ {xs st a d c after}, core.compare xs st a d c = some (true,after) →
      ∃ depth, Root.PiReceipt read pre v ds core.heads sortCall calls depth (some st) xs a d c true (some after))
    (inferred : ∀ {n} {Γ : Ctx n} {xs h st k later}, Bound read xs Γ → infer st xs h = some (k,later) →
      PhysicalTyping read (signature (v.graph ds)) ⟨n,Γ⟩ h k) :
    CheckFormedSound.Effects read (signature (v.graph ds)) (ops read pre v ds core infer) where
  inferred := inferred
  sorted := fun _ ran input => sort_reduces live packed heads ran input
  head := fun _ ran input => head_reduces live packed heads ran input
  inserted := insert_read @inserted
  lambda := lambda_row
  pi := pi_row
  equalRows := structural_read live
  compared := fun _ ran _ left right => compared live packed heads @comparison ran left right

theorem effects (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : RecursiveInference.Effects read v pre ds core)
    (inferred : ∀ {n} {Γ : Ctx n} {xs h st k later}, Bound read xs Γ → infer st xs h = some (k,later) →
      PhysicalTyping read (signature (v.graph ds)) ⟨n,Γ⟩ h k) :
    CheckFormedSound.Effects read (signature (v.graph ds)) (ops read pre v ds core infer) :=
  effects_of_primitives live packed prim.heads (fun ran => (prim.leaves.inserted ran).2) prim.comparison inferred

-- A state invariant may restrict which inference requests are meaningful.
-- The other physical operations have the same readback for every such request.
theorem ordinary (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : RecursiveInference.Effects read v pre ds core) :
    CheckFormedSound.Effects read (signature (v.graph ds))
      {(ops read pre v ds core infer) with infer := fun _ _ _ => none} :=
  effects (infer:=fun _ _ _ => none) live packed prim (by intros; contradiction)

namespace Example

private abbrev subject : Key := ⟨1,1⟩
private abbrev arg : Key := ⟨2,1⟩
private abbrev body : Key := ⟨3,1⟩
private abbrev fn : Key := ⟨4,1⟩
private abbrev redex : Key := ⟨5,1⟩
private def rows : List (Key × TermRow Key) :=
  [(subject,.sort 0),(arg,.sort 2),(body,.variable 0),(fn,.lambda subject body),(redex,.apply fn arg)]
private abbrev identifiers := rows.map Prod.fst
private abbrev reader : Reader := fun h => rows.lookup h
private abbrev view : View identifiers := (reindex reader identifiers).get (by decide)
private def calls : RecursiveInference.Operations Nat where
  heads := ⟨fun _ st => (none,st),fun b x st =>
    if b = body ∧ x = arg then some (arg,st+1) else none,fun _ _ _ => none⟩
  leaves := ⟨fun _ _ => none,fun _ st => (0,st),fun h _ => reader h,
    fun _ _ _ => none,fun _ _ => none,fun _ st => (.error 0,st)⟩
  insertPi _ _ _ := none
  compare _ _ _ _ _ := none
  replace _ _ _ := none
private abbrev checkOps := ops reader [] view [] calls (fun _ _ _ => none)

-- The submitted subject is U0, but its supplied inferred handle points to
-- (λx.x) U2. One substitution spends the last credit and advances the heap.
theorem inferred_redex :
    checkOps.sort (1,4) [] subject redex = some (2,0,5) ∧
    checkOps.head (1,4) [] redex = some (arg,0,5) ∧
    checkOps.sort (0,4) [] subject redex = none ∧
    checkOps.sort (1,4) [] subject fn = none := ⟨rfl,rfl,rfl,rfl⟩

end Example

#print axioms Example.inferred_redex
#print axioms head_reduces
#print axioms sort_reduces
#print axioms effects_of_primitives
#print axioms effects
#print axioms ordinary
end Omega.Strengthening.Runtime.CheckFormedEffects