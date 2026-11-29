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
private def readClosed (v : View ids) (ds : List (DeclRow (Fin ids.length))) (h : Key) : Option (Tm 0) := do
  let i ← rank ids h
  readTerm (v.graph ds) ids.length 0 i

def equalRows (v : View ids) (ds : List (DeclRow (Fin ids.length))) (q : Query Key) : Bool :=
  match readClosed v ds q.left,readClosed v ds q.right with
  | some a,some b => decide (erase a = erase b)
  | _,_ => false

private theorem reading (live : reindex read ids = some v) (ok : readClosed v ds h = some t) :
    Reads read h (erase t) := by
  obtain ⟨i,ranked,term⟩ := Option.bind_eq_some_iff.mp ok
  rw [← rank_sound ranked]
  exact (physical_readback live ds i t).mpr term

theorem equalRows_read (live : reindex read ids = some v)
    (equal : equalRows v ds q = true) (goal : Reads read q.right t) : Reads read q.left t := by
  unfold equalRows at equal
  split at equal
  · rename_i a b left right
    have lhs := reading live left
    have rhs := reading live right
    rwa [of_decide_eq_true equal,unique_read rhs goal] at lhs
  · contradiction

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
#print axioms checked_structural
#print axioms authorized_structural
end Root
end Omega.Strengthening.Runtime
