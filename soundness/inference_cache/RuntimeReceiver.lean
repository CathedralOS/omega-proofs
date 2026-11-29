import RuntimeGrantPaths
import RuntimeSignatureLoop
import ApplicationWrites

namespace Omega.Strengthening.Runtime
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow.Compiled (program)
open Omega.DriverFlow.Application (selectedBody selectedArgument)

-- A closed ordinary receiver uses the checks for earlier declarations, the
-- observed inference writes, and a completed grant walk on the original keys.
-- The conversion of the inferred type to the requested type is explicit.
theorem authorized_ordinary_writes {read : Reader} {ids : List Key} {v : View ids}
    {ds : List (DeclRow (Fin ids.length))} (live : reindex read ids = some v) (actual : List DeclarationEntry)
    (declarations : projectDeclarations v actual = some ds)
    (op : SignatureLoop.Operations σ) (calls : SignatureLoop.Sound read v op)
    (prior : SignatureLoop.Accepted op pre)
    (checked : SignatureLoop.extendSignature op pre added state = some (.accepted actual last))
    (h e : Fin ids.length) (I T : Tm 0)
    (inferred : Reads read k (erase I)) (requested : Reads read ids[e.val] (erase T))
    (comparison : Conv (signature (v.graph ds)) I T)
    (q : Request Locals Key) (subject : q.term = ids[h.val]) (atRoot : q.context = ⟨0,.empty⟩)
    (wanted : RecordedRequest v ds limit scopes q)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧
      ∃ i j : Fin ids.length, ids[i.val] = w.request.term ∧ ids[j.val] = w.child ∧
        WriteRead (v.graph ds) (fun p z => PhysicalReplace read
          ids[(selectedBody p).val] ids[(selectedArgument p).val] ids[z.val]) w.request.context i j)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] q.term ids[e.val]) out)
    (grants : List Nat)
    (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read q.term (erase t) ∧
      ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
        ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  have report := completed_physical_report walk
  rw [subject] at report
  have formation := (SignatureLoop.extend_signature_formed live calls prior checked declarations).2
  exact authorized_physical_typing live actual declarations formation
    h e I T inferred requested comparison q subject atRoot (arena_application_return live ds past wanted run writes)
    ((key_report_iff live declarations (heapRoots [] h e)).mp report) grants policy

#print axioms authorized_ordinary_writes
end Omega.Strengthening.Runtime
