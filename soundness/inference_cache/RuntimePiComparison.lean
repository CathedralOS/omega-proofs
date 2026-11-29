import RuntimeHeadCheck
import PiProtocol

namespace Omega.Strengthening.Runtime.Root
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow.RootCheck
open Omega.DriverFlow.Application (selectedBody selectedArgument)
open Omega.DriverFlow.PiProgram (Calls Child Returns)

variable {read : Reader} {ids : List Key} {v : View ids} {ds : List (DeclRow (Fin ids.length))}
  {actual : List DeclarationEntry} {ops : HeadMachine.Operations σ}

private theorem delegated_heads
    (relevant : sort initial q.carrier value = (some (budget,s),.ok false))
    (returned : compareQuery read actual v ds ops sort q value initial =
      (some (remaining,last),.ok (.delegated l r c))) (prim : HeadMachine.PrimitiveReads read ops) :
    HeadReduction.Returned read actual q.left l ∧ HeadReduction.Returned read actual q.right r := by
  let actions := comparisonOps read actual v ds ops sort q.carrier
  change Omega.DriverFlow.CompareProgram.run actions _ _ _ _ _ = _ at returned
  have sorted : actions.sort initial q.carrier value = (some (budget,s),.ok false) := relevant
  cases original : equalRows v ds ⟨q.left,q.right,q.carrier⟩ with
  | true =>
    rw [Omega.DriverFlow.CompareProgram.original actions _ _ _ _ _ sorted original] at returned
    simp [actions,comparisonOps] at returned
  | false =>
    rw [Omega.DriverFlow.CompareProgram.normalized actions _ _ _ _ _ sorted original] at returned
    cases first : HeadMachine.normalizeFinite ids read actual ops q.left budget s with
    | none => simp [actions,comparisonOps,normalizedState,first] at returned
    | some t =>
      obtain ⟨a,k,m⟩ := t
      cases second : HeadMachine.normalizeFinite ids read actual ops q.right k m with
      | none => simp [actions,comparisonOps,normalizedState,first,second] at returned
      | some t =>
        obtain ⟨b,j,o⟩ := t
        cases eq : equalRows v ds ⟨a,b,q.carrier⟩ <;>
          simp [actions,comparisonOps,normalizedState,first,second,eq] at returned
        obtain ⟨_,⟨rfl,rfl,_⟩⟩ := returned
        exact ⟨HeadMachine.finite_returned prim first,HeadMachine.finite_returned prim second⟩

/-- The child comparison must itself deliver its result. The depth bounds the
number of nested delegated Π pairs; original and normalized structural hits are leaves. -/
def PiReceipt (read : Reader) (actual : List DeclarationEntry) (v : View ids)
    (ds : List (DeclRow (Fin ids.length))) (ops : HeadMachine.Operations σ)
    (sort : List Key → SortCall σ) (calls : Calls (ComparisonState σ) Key L) :
    Nat → Child (ComparisonState σ) Key
  | 0 => fun _ _ _ _ _ _ _ => False
  | depth+1 => fun initial ctx left right shared answer final =>
    ∃ value before budget heap remaining last exit,
      calls.infer initial ctx shared value before ∧
      sort ctx before shared value = (some (budget,heap),.ok false) ∧
      compareQuery read actual v ds ops (sort ctx) ⟨left,right,shared⟩ value before =
        (some (remaining,last),.ok exit) ∧
      match exit with
      | .complete yes => yes = answer ∧ final = some (remaining,last)
      | .delegated l r _ =>
        ∃ ld lc rd rc, read l = some (.pi ld lc) ∧ read r = some (.pi rd rc) ∧
          Returns calls (PiReceipt read actual v ds ops sort calls depth)
            (Omega.DriverFlow.PiProgram.run ctx ld lc rd rc) (some (remaining,last)) answer final

private theorem pi_parts (src : Reads read h (erase t)) (row : read h = some (.pi d c)) :
    ∃ A B, t = .pi A B ∧ Reads read d (erase A) ∧ Reads read c (erase B) := by
  cases t <;> cases src <;> simp_all
  exact ⟨_,_,⟨rfl,rfl⟩,‹_›,‹_›⟩

private theorem append_steps {t u w : Tm n} (a : Steps sig t u) (b : Steps sig u w) : Steps sig t w := by
  induction a with
  | refl => exact b
  | cons st _ ih => exact .cons st (ih b)

private theorem pi_steps {A C : Tm n} {B D : Tm (n+1)}
    (dom : Steps sig A C) (cod : Steps sig B D) : Steps sig (.pi A B) (.pi C D) := by
  have left : Steps sig (.pi A B) (.pi C B) := by
    induction dom with
    | refl => exact .refl
    | cons st _ ih => exact .cons (.piL st) ih
  apply append_steps left
  clear left dom
  induction cod with
  | refl => exact .refl
  | cons st _ ih => exact .cons (.piR st) ih

theorem pi_receipt_converts (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) {sort : List Key → SortCall σ}
    {calls : Calls (ComparisonState σ) Key L} {I T : Tm n}
    (receipt : PiReceipt read actual v ds ops sort calls depth initial ctx left right shared true final)
    (inferred : Reads read left (erase I)) (requested : Reads read right (erase T)) :
    Conv (signature (v.graph ds)) I T := by
  induction depth generalizing n initial ctx left right shared final with
  | zero => exact False.elim receipt
  | succ d ih =>
    obtain ⟨val,start,b,s,remaining,last,exit,_,relevant,comparison,rest⟩ := receipt
    cases exit with
    | complete yes =>
      obtain ⟨rfl,_⟩ := rest
      exact comparison_converts live packed prim relevant comparison inferred requested
    | delegated l r c =>
      obtain ⟨ld,lc,rd,rc,lp,rp,steps⟩ := rest
      obtain ⟨h,k⟩ := delegated_heads relevant comparison prim
      obtain ⟨a,ar,as⟩ := HeadReduction.returns_steps live packed h inferred
      obtain ⟨b,br,bs⟩ := HeadReduction.returns_steps live packed k requested
      obtain ⟨A,B,rfl,dom₁,cod₁⟩ := pi_parts ar lp
      obtain ⟨C,D,rfl,dom₂,cod₂⟩ := pi_parts br rp
      obtain ⟨_,_,_,_,_,_,_,_,_,_,dc,_,_,_,_,_,_,_,_,_,bc⟩ :=
        (Omega.DriverFlow.PiProgram.accepted _ _).mp steps
      obtain ⟨a,la,ra⟩ := ih dc dom₁ dom₂
      obtain ⟨b,lb,rb⟩ := ih bc cod₁ cod₂
      exact ⟨.pi a b,append_steps as (pi_steps la lb),append_steps bs (pi_steps ra rb)⟩

def piObserved (p : Host Key Locals Key) (read : Reader) (actual : List DeclarationEntry)
    (v : View ids) (ds : List (DeclRow (Fin ids.length))) (ops : HeadMachine.Operations σ)
    (sort : List Key → SortCall σ) (calls : Calls (ComparisonState σ) Key L) : Host Key Locals Key :=
  {p with observed := fun ctx q yes => p.observed ctx q yes ∧ (yes = true →
    ∃ depth initial final, PiReceipt read actual v ds ops sort calls depth initial ctx q.left q.right q.carrier true final)}

theorem checked_pi_receipt {p : Host Key Locals Key} (live : reindex read ids = some v)
    (packed : projectDeclarations v actual = some ds) (prim : HeadMachine.PrimitiveReads read ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx goal))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx w))
    (empty : p.context ctx = ⟨0,.empty⟩) (requested : Reads read goal (erase T))
    (exec : Exec (piObserved p read actual v ds ops sort calls)
      (.ready (ordinary (piObserved p read actual v ds ops sort calls) ctx w goal) ctx initial) final hist)
    (fresh : ∀ e ∈ hist, RecordedRequest v ds limit scopes e.request ∧
      RecordedTyping ids read (signature (v.graph ds)) e.request.context e.request.term e.child) :
    CheckedAt read (signature (v.graph ds)) w T := by
  obtain ⟨_,k,_,_,typed,_,_,matched⟩ := physical_children
    (p := piObserved p read actual v ds ops sort calls) live past goalRequest witnessRequest exec fresh
  rw [show (piObserved p read actual v ds ops sort calls).context ctx = ⟨0,.empty⟩ from empty] at typed
  obtain ⟨t,I,termRead,typeRead,synth⟩ := typed
  obtain ⟨_,_,_,receipt⟩ := matched rfl
  exact ⟨k,I,⟨t,I,termRead,typeRead,synth⟩,typeRead,
    pi_receipt_converts live packed prim receipt typeRead requested⟩

theorem authorized_pi_receipt {p : Host Key Locals Key} (live : reindex read ids = some v) (actual : List DeclarationEntry)
    (decls : projectDeclarations v actual = some ds)
    (formed : GoodSig (signature (v.graph ds)))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (prim : HeadMachine.PrimitiveReads read ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx ids[e.val]))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx ids[h.val]))
    (empty : p.context ctx = ⟨0,.empty⟩)
    (exec : Exec (piObserved p read actual v ds ops sort phases)
      (.ready (ordinary (piObserved p read actual v ds ops sort phases) ctx ids[h.val] ids[e.val]) ctx initial) final hist)
    (writes : ∀ z ∈ hist, RecordedRequest v ds limit scopes z.request ∧
      ∃ i j : Fin ids.length, ids[i.val] = z.request.term ∧ ids[j.val] = z.child ∧
        WriteRead (v.graph ds) (fun q r => PhysicalReplace read
          ids[(selectedBody q).val] ids[(selectedArgument q).val] ids[r.val]) z.request.context i j)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  have fresh (z) (mem : z ∈ hist) := recorded_ordinary_write live ds (writes z mem)
  obtain ⟨_,I,typed,inferred,cv⟩ := checked_pi_receipt live decls prim past goalRequest witnessRequest empty requested exec fresh
  exact authorized_physical_typing live actual decls formed h e I T inferred requested cv
    (p.request ctx ids[h.val]) rfl empty (empty ▸ typed)
    ((key_report_iff live decls (heapRoots [] h e)).mp (completed_physical_report walk)) grants policy

#print axioms authorized_pi_receipt
#print axioms pi_receipt_converts
#print axioms checked_pi_receipt
end Omega.Strengthening.Runtime.Root
