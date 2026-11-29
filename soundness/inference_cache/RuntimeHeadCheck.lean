import RuntimeCheck
import RuntimeHeadMachine

namespace Omega.Strengthening.Runtime.Root
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow.RootCheck
open Omega.DriverFlow.Application (selectedBody selectedArgument)

variable {read : Reader} {ids : List Key} {v : View ids}
  {ds : List (DeclRow (Fin ids.length))} {actual : List DeclarationEntry} {p : Host B Locals Key}

-- Each comparison operand has its own reduction and may finish at a different
-- physical key. Compare the returned trees, then join the two reduction paths.
theorem returned_heads_convert (live : reindex read ids = some v)
    (packed : projectDeclarations v actual = some ds)
    (leftRun : HeadReduction.Returned read actual left leftHead)
    (rightRun : HeadReduction.Returned read actual right rightHead)
    (sameRows : equalRows v ds ⟨leftHead,rightHead,carrier⟩ = true)
    {I T : Tm n} (leftRead : Reads read left (erase I)) (rightRead : Reads read right (erase T)) :
    Conv (signature (v.graph ds)) I T := by
  obtain ⟨a,leftHeadRead,leftSteps⟩ := HeadReduction.returns_steps live packed leftRun leftRead
  obtain ⟨b,rightHeadRead,rightSteps⟩ := HeadReduction.returns_steps live packed rightRun rightRead
  have sameTree := unique_read leftHeadRead (equalRows_read live sameRows rightHeadRead)
  have sameTerm : a = b := Option.some.inj (((scope_exact _ _ a).mpr rfl).symm.trans
    ((scope_exact _ _ b).mpr sameTree))
  exact ⟨b,sameTerm ▸ leftSteps,rightSteps⟩

-- The comparator evaluates left and right in order on one arena and budget.
-- Equality is checked on the exact returned handles, after the second call.
def compareHeads (read : Reader) (actual : List DeclarationEntry) (v : View ids)
    (ds : List (DeclRow (Fin ids.length))) (ops : HeadMachine.Operations σ)
    (q : Query Key) (leftFuel rightFuel budget : Nat) (s : σ) : Option (Bool × Nat × σ) := do
  let (l,remaining,mid) ← HeadMachine.normalize read actual ops leftFuel q.left budget s
  let (r,left,last) ← HeadMachine.normalize read actual ops rightFuel q.right remaining mid
  return (equalRows v ds ⟨l,r,q.carrier⟩,left,last)

theorem comparison_converts (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (prim : HeadMachine.PrimitiveReads read ops)
    (success : compareHeads read actual v ds ops q leftFuel rightFuel budget s = some (true,left,last))
    {I T : Tm n} (inferred : Reads read q.left (erase I)) (requested : Reads read q.right (erase T)) :
    Conv (signature (v.graph ds)) I T := by
  unfold compareHeads at success
  cases lrun : HeadMachine.normalize read actual ops leftFuel q.left budget s with
  | none => simp [lrun] at success
  | some pair =>
    obtain ⟨l,remaining,mid⟩ := pair
    cases rrun : HeadMachine.normalize read actual ops rightFuel q.right remaining mid with
    | none => simp [lrun,rrun] at success
    | some pair =>
      obtain ⟨r,b,t⟩ := pair
      simp [lrun,rrun] at success
      exact returned_heads_convert live packed (HeadMachine.returned prim lrun) (HeadMachine.returned prim rrun)
        success.1 inferred requested

def headStructural (p : Host B Locals Key) (read : Reader) (actual : List DeclarationEntry)
    (v : View ids) (ds : List (DeclRow (Fin ids.length))) (ops : HeadMachine.Operations σ) : Host B Locals Key :=
  {p with observed := fun ctx q yes => p.observed ctx q yes ∧ (yes = true →
    ∃ lf rf budget s left last, compareHeads read actual v ds ops q lf rf budget s = some (true,left,last))}

theorem checked_returned_heads (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (prim : HeadMachine.PrimitiveReads read ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx goal))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx w))
    (empty : p.context ctx = ⟨0,.empty⟩) (requested : Reads read goal (erase T))
    (exec : Exec (headStructural p read actual v ds ops)
      (.ready (ordinary (headStructural p read actual v ds ops) ctx w goal) ctx initial) final hist)
    (fresh : ∀ e ∈ hist, RecordedRequest v ds limit scopes e.request ∧
      RecordedTyping ids read (signature (v.graph ds)) e.request.context e.request.term e.child) :
    CheckedAt read (signature (v.graph ds)) w T := by
  obtain ⟨_,k,_,_,typed,_,_,matched⟩ :=
    physical_children (p := headStructural p read actual v ds ops) live past goalRequest witnessRequest exec fresh
  rw [show (headStructural p read actual v ds ops).context ctx = ⟨0,.empty⟩ from empty] at typed
  obtain ⟨t,I,termRead,typeRead,synth⟩ := typed
  obtain ⟨_,_,_,_,_,_,comparison⟩ := matched rfl
  exact ⟨k,I,⟨t,I,termRead,typeRead,synth⟩,typeRead,
    comparison_converts live packed prim comparison typeRead requested⟩

-- Authorization starts from the submitted witness and requested goal. The
-- matched heads only justify the change of type after witness inference.
theorem authorized_returned_heads (live : reindex read ids = some v) (actual : List DeclarationEntry)
    (decls : projectDeclarations v actual = some ds)
    (ops : HeadMachine.Operations σ) (phases : SortCallback.Phases (Nat × σ))
    (sorts : HeadMachine.SortEvidence read v ops phases)
    (bodies : ∀ {pre ds h ty s last}, projectDeclarations v pre = some ds →
      checkBody pre 0 h ty s = (true,last) →
      ∃ T : Tm 0, Reads read ty (erase T) ∧ CheckedAt read (signature (v.graph ds)) h T)
    (prior : SignatureLoop.Accepted (SortCallback.operations read phases checkBody) pre)
    (signatureRun : SignatureLoop.extendSignature (SortCallback.operations read phases checkBody) pre added state =
      some (.accepted actual last))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (prim : HeadMachine.PrimitiveReads read ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx ids[e.val]))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx ids[h.val]))
    (empty : p.context ctx = ⟨0,.empty⟩)
    (exec : Exec (headStructural p read actual v ds ops)
      (.ready (ordinary (headStructural p read actual v ds ops) ctx ids[h.val] ids[e.val]) ctx initial) final hist)
    (writes : ∀ z ∈ hist, RecordedRequest v ds limit scopes z.request ∧
      ∃ i j : Fin ids.length, ids[i.val] = z.request.term ∧ ids[j.val] = z.child ∧
        WriteRead (v.graph ds) (fun q r => PhysicalReplace read
          ids[(selectedBody q).val] ids[(selectedArgument q).val] ids[r.val]) z.request.context i j)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  have calls := SortCallback.signature_calls live (HeadMachine.sort_evidence prim sorts) bodies
  have good := (SignatureLoop.extend_signature_formed live calls prior signatureRun decls).2
  have fresh (z) (mem : z ∈ hist) := recorded_ordinary_write live ds (writes z mem)
  obtain ⟨_,I,typed,inferred,cv⟩ := checked_returned_heads live decls prim past goalRequest witnessRequest empty requested exec fresh
  exact authorized_physical_typing live actual decls good h e I T inferred requested cv
    (p.request ctx ids[h.val]) rfl empty (empty ▸ typed)
    ((key_report_iff live decls (heapRoots [] h e)).mp (completed_physical_report walk)) grants policy

#print axioms returned_heads_convert
#print axioms comparison_converts
#print axioms checked_returned_heads
#print axioms authorized_returned_heads
end Omega.Strengthening.Runtime.Root
