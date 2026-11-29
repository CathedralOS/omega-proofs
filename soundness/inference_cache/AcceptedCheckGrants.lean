import FiniteCheckExecution

namespace Omega.Strengthening.Runtime.PhysicalCheckReturn
open ArenaGrants StoredGraph CacheScope.Session RecursiveInference
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

private theorem observed_body (op : SignatureLoop.Operations (State σ)) {q : Entry σ}
    (seen : observeRow op pre e s = ((true,last),some q)) :
    op.checkBody q.pre q.arity q.witness q.goal q.start = (true,q.finish) := by
  cases sorted : op.inferSort pre e.levelArity e.type s with | mk result mid =>
    cases result with
    | none => simp [observeRow,sorted] at seen
    | some level =>
      cases body : e.body with
      | none => simp [observeRow,sorted,body] at seen
      | some w =>
        cases run : op.checkBody pre e.levelArity w e.type mid with | mk yes out =>
          cases yes <;> simp [observeRow,sorted,body,run] at seen
          obtain ⟨rfl,rfl⟩ := seen
          exact run

-- The row observer adds a body only after the body callback returned true.
-- Its saved prefix and input/output heaps are those of that callback.
theorem calls_accepted (op : SignatureLoop.Operations (State σ)) {q : Entry σ}
    (member : q ∈ calls op pre pending start) :
    op.checkBody q.pre q.arity q.witness q.goal q.start = (true,q.finish) := by
  induction pending generalizing pre start with
  | nil => cases member
  | cons e es ih =>
    cases kind : e.ordinary with
    | false => simp [calls,kind] at member
    | true =>
      cases seen : observeRow op pre e start with | mk result possible =>
        obtain ⟨yes,last⟩ := result
        cases yes with
        | false => simp [calls,kind,seen] at member
        | true =>
          have found : q ∈ possible.toList ++ calls op (pre++[e]) es last := by
            simpa [calls,kind,seen] using member
          rcases List.mem_append.mp found with there|later
          · cases possible with
            | none => cases there
            | some body =>
              obtain rfl : q = body := List.mem_singleton.mp there
              exact observed_body op seen
          · exact ih later

def parsedForest {read : Reader} {v : View ids} {ops : CheckTranscript.Operations σ} (capture : CheckTranscript.Capture read v pre ds ops w goal) : CallAlignment.Calls :=
  (CallNesting.callForest (fun _ => none) capture.journal).get (by
    obtain ⟨f,found,_⟩ := capture.forest
    simp [found])

-- The execution already carries the Check result and all direct inference
-- records. These two fields tie the scheduler and its typed children to them.
structure Execution.Semantics {read : Reader} {v : View ids} {src : Source σ}
    (e : Execution read v pre ds src w goal start finish) where
  capture : CheckTranscript.Capture read v pre ds e.toInvocation.ops w goal
  supported : CheckTranscript.Supported capture (parsedForest capture) e.records

def Execution.certify {read : Reader} {v : View ids} {src : Source σ}
    (e : Execution read v pre ds src w goal start finish) (semantics : e.Semantics) :
    Return read v pre ds src w goal start finish where
  toExecution := e
  capture := semantics.capture
  forest := parsedForest semantics.capture
  parsed := (Option.some_get _).symm
  supported := semantics.supported

noncomputable def acceptedExecution {read : Reader} {v : View ids} {src : Source σ}
    (packed : projectDeclarations v pre = some ds)
    (accepted : src.check read v pre 0 w goal start = (true,finish)) (extra : List σ) :
    Execution read v pre ds src w goal start finish :=
  Classical.choose (execution_covering_of_accepted packed accepted extra)

theorem acceptedExecution_covers {read : Reader} {v : View ids} {src : Source σ}
    (packed : projectDeclarations v pre = some ds)
    (accepted : src.check read v pre 0 w goal start = (true,finish)) (extra : List σ) :
    (acceptedExecution packed accepted extra).toInvocation.toWindow.Covers extra :=
  Classical.choose_spec (execution_covering_of_accepted packed accepted extra)

-- A body entry identifies its own successful Check. The caller supplies its
-- scheduler evidence only after this invocation appears in the actual traversal.
noncomputable def bodyExecution (read : Reader) (v : View ids) (src : Source σ)
    (sortCalls : SignatureInvocations.Calls σ) {q : Entry σ} {rows : List (DeclRow (Fin ids.length))}
    (member : q ∈ calls (signatureOp read ids src sortCalls (src.check read v)) [] actual start)
    (zero : q.arity = 0) (packed : projectDeclarations v q.pre = some rows) (extra : List σ) :
    Execution read v q.pre rows src q.witness q.goal q.start q.finish := by
  have returned := calls_accepted _ member
  change src.check read v q.pre q.arity q.witness q.goal q.start = (true,q.finish) at returned
  exact acceptedExecution packed (zero ▸ returned) extra

theorem authorized_accepted {σ : Type} {read : Reader} {ids : List Key} {v : View ids}
    {actual : List DeclarationEntry} {ds : List (DeclRow (Fin ids.length))}
    {start middle finish : State σ} (live : reindex read ids = some v) (decls : projectDeclarations v actual = some ds)
    (src : Source σ) (sortCalls : SignatureInvocations.Calls σ)
    (prim : HeadMachine.PrimitiveReads read src.arena.heads)
    (entries : SignatureInvocations.InferenceEvidence read v (src.sortCalls sortCalls))
    (signatureRun : SignatureLoop.checkSignature (signatureOp read ids src sortCalls (src.check read v)) actual start =
      some (.accepted actual middle))
    (bodies : ∀ (q : Entry σ) (member : q ∈ calls (signatureOp read ids src sortCalls (src.check read v)) [] actual start)
      (zero : q.arity = 0) {rows : List (DeclRow (Fin ids.length))} (packed : projectDeclarations v q.pre = some rows),
      ∃ extra : List σ, Nonempty (bodyExecution read v src sortCalls member zero packed extra).Semantics)
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (root : src.check read v actual 0 ids[h.val] ids[e.val] middle = (true,finish))
    (rootEvidence : ∃ extra : List σ, Nonempty (acceptedExecution decls root extra).Semantics)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat)
    (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  obtain ⟨extra,⟨semantics⟩⟩ := rootEvidence
  apply authorized_external live decls src sortCalls prim entries signatureRun _ h e T requested
    ((acceptedExecution decls root extra).certify semantics) walk grants policy
  intro q member zero rows packed
  obtain ⟨heaps,⟨evidence⟩⟩ := bodies q member zero packed
  exact ⟨(bodyExecution read v src sortCalls member zero packed heaps).certify evidence⟩

#print axioms calls_accepted
#print axioms Execution.certify
#print axioms authorized_accepted
end Omega.Strengthening.Runtime.PhysicalCheckReturn
