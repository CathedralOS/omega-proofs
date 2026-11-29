import RootCheck
import RuntimeSignatureLoop
import ApplicationWrites
import RuntimeGrantPaths

namespace Omega.Strengthening.Runtime
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow (RootCheck.Host RootCheck.Query)
namespace Root
open Omega.DriverFlow.RootCheck

variable {read : Reader} {ids : List Key} {v : View ids}
  {ds : List (DeclRow (Fin ids.length))} {p : Host B Locals Key}

-- The goal inference may populate the cache before the witness uses it. All
-- fresh writes are supplied just once, for the complete root execution.
theorem physical_children (live : reindex read ids = some v)
    (past : PhysicalHistory v ds s limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx goal))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx w))
    (exec : Exec p (.ready (ordinary p ctx w goal) ctx initial) final hist)
    (fresh : ∀ e ∈ hist, RecordedRequest v ds limit scopes e.request ∧
      RecordedTyping ids read s e.request.context e.request.term e.child) :
    ∃ goalType result carrier, PhysicalTyping read s (p.context ctx) goal goalType ∧
      PhysicalTyping read s (p.context ctx) w result ∧
      p.sharedSort ctx goal goalType = some carrier ∧ p.observed ctx ⟨result,goal,carrier⟩ true := by
  obtain ⟨d⟩ := successful exec
  have goalWrites := fun e (mem : e ∈ d.goalWrites) => fresh e (by simp [d.history,mem])
  have initialWitness : PhysicalHistory v ds s limit scopes read d.afterGoal :=
    .run past d.goalRun goalWrites
  exact ⟨d.goalType,d.actual,d.carrier,
    arena_handle_return live past goalRequest d.goalRun goalWrites,
    arena_handle_return live initialWitness witnessRequest d.witnessRun
      (fun e mem => fresh e (by simp [d.history,mem])),d.formed,d.compared⟩

-- Validate a structural comparison record by inspecting both physical trees.
-- Missing keys fail, even when both are missing. Different keys may agree.
private -- Rust compares the stored rows before typing their free variables. The
-- physical keys select the roots, and postorder readback follows every child.
def sameTreeRows (g : Graph) : Nat → Fin g.size → Fin g.size → Bool
  | 0,_,_ => false
  | n+1,i,j =>
    match g.sourceRow i,g.sourceRow j with
    | .variable a,.variable b | .constant a,.constant b | .sort a,.sort b => a == b
    | .pi a b,.pi c d | .lambda a b,.lambda c d | .apply a b,.apply c d =>
      sameTreeRows g n (widen i a) (widen j c) && sameTreeRows g n (widen i b) (widen j d)
    | _,_ => false

private theorem sameTreeRows_iff (g : Graph) (i j : Fin g.size) (enough : i.val < fuel) :
    sameTreeRows g fuel i j = true ↔ treeAt g i = treeAt g j := by
  induction fuel generalizing i j with
  | zero => omega
  | succ n ih =>
    have child (a : Fin i.val) (b : Fin j.val) :=
      ih (widen i a) (widen j b) (show a.val < n by have := a.isLt; omega)
    conv => rhs; lhs; rw [treeAt]
    conv => rhs; rhs; rw [treeAt]
    cases l : g.sourceRow i <;> cases r : g.sourceRow j <;> simp [sameTreeRows,l,r,child]

def equalRows (v : View ids) (ds : List (DeclRow (Fin ids.length))) (q : Query Key) : Bool :=
  match rank ids q.left,rank ids q.right with
  | some i,some j => sameTreeRows (v.graph ds) ids.length i j
  | _,_ => false

theorem equalRows_read (live : reindex read ids = some v)
    (equal : equalRows v ds q = true) (goal : Reads read q.right t) : Reads read q.left t := by
  unfold equalRows at equal
  split at equal
  · rename_i i j left right
    have trees := (sameTreeRows_iff (v.graph ds) (fuel:=ids.length) i j i.isLt).mp equal
    have lhs := view_reads live ds i
    have rhs := view_reads live ds j
    rw [rank_sound left] at lhs
    rw [rank_sound right] at rhs
    rwa [trees,unique_read rhs goal] at lhs
  · contradiction

theorem equalRows_exact (live : reindex read ids = some v) (l : q.left ∈ ids) (r : q.right ∈ ids)
    (lhs : Reads read q.left a) (rhs : Reads read q.right b) :
    equalRows v ds q = true ↔ a = b := by
  constructor
  · exact fun eq => unique_read lhs (equalRows_read live eq rhs)
  · intro eq
    let i : Fin ids.length := ⟨ids.idxOf q.left,List.idxOf_lt_length_iff.mpr l⟩
    let j : Fin ids.length := ⟨ids.idxOf q.right,List.idxOf_lt_length_iff.mpr r⟩
    have left : rank ids q.left = some i := by simp [rank,handle,i,List.idxOf_lt_length_iff.mpr l]
    have right : rank ids q.right = some j := by simp [rank,handle,j,List.idxOf_lt_length_iff.mpr r]
    simp only [equalRows,left,right]
    apply (sameTreeRows_iff (v.graph ds) (fuel:=ids.length) i j i.isLt).mpr
    have aRead := view_reads live ds i
    have bRead := view_reads live ds j
    rw [rank_sound left] at aRead
    rw [rank_sound right] at bRead
    exact (unique_read aRead lhs).trans (eq.trans (unique_read rhs bRead))

-- Restrict the observer to the comparator's structural success case. A
-- positive observation must pass the independent, executable row comparison.
def structural (p : Host B Locals Key) (v : View ids) (ds : List (DeclRow (Fin ids.length))) : Host B Locals Key :=
  {p with observed := fun ctx q yes => p.observed ctx q yes ∧ (yes = true → equalRows v ds q = true)}

theorem checked_structural (live : reindex read ids = some v)
    (past : PhysicalHistory v ds s limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx goal))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx w))
    (empty : p.context ctx = ⟨0,.empty⟩) (requested : Reads read goal (erase T))
    (exec : Exec (structural p v ds) (.ready (ordinary (structural p v ds) ctx w goal) ctx initial) final hist)
    (fresh : ∀ e ∈ hist, RecordedRequest v ds limit scopes e.request ∧
      RecordedTyping ids read s e.request.context e.request.term e.child) :
    CheckedAt read s w T := by
  obtain ⟨_,k,_,_,typed,_,_,rowsAgree⟩ := physical_children (p := structural p v ds) live past goalRequest witnessRequest exec fresh
  rw [show (structural p v ds).context ctx = ⟨0,.empty⟩ from empty] at typed
  exact ⟨k,T,typed,equalRows_read live (rowsAgree rfl) requested,T,.refl,.refl⟩

theorem authorized_structural (live : reindex read ids = some v) (actual : List DeclarationEntry)
    (decls : projectDeclarations v actual = some ds)
    (op : SignatureLoop.Operations σ) (contracts : SignatureLoop.Sound read v op)
    (prior : SignatureLoop.Accepted op pre)
    (signatureRun : SignatureLoop.extendSignature op pre added state = some (.accepted actual last))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx ids[e.val]))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx ids[h.val]))
    (empty : p.context ctx = ⟨0,.empty⟩)
    (exec : Exec (structural p v ds)
      (.ready (ordinary (structural p v ds) ctx ids[h.val] ids[e.val]) ctx initial) final hist)
    (writes : ∀ z ∈ hist, RecordedRequest v ds limit scopes z.request ∧
      ∃ i j : Fin ids.length, ids[i.val] = z.request.term ∧ ids[j.val] = z.child ∧
        WriteRead (v.graph ds) (fun q r => PhysicalReplace read
          ids[(Omega.DriverFlow.Application.selectedBody q).val] ids[(Omega.DriverFlow.Application.selectedArgument q).val]
          ids[r.val]) z.request.context i j)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  have good := (SignatureLoop.extend_signature_formed live contracts prior signatureRun decls).2
  have fresh (z) (mem : z ∈ hist) := recorded_ordinary_write live ds (writes z mem)
  obtain ⟨_,I,typed,inferred,cv⟩ := checked_structural live past goalRequest witnessRequest empty requested exec fresh
  exact authorized_physical_typing live actual decls good h e I T inferred requested cv
    (p.request ctx ids[h.val]) rfl empty (empty ▸ typed)
    ((key_report_iff live decls (heapRoots [] h e)).mp (completed_physical_report walk)) grants policy

#print axioms physical_children
#print axioms equalRows_read
#print axioms equalRows_exact
#print axioms checked_structural
#print axioms authorized_structural
end Root
end Omega.Strengthening.Runtime
