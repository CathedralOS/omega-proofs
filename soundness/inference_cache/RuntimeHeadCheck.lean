import RuntimeCheck
import RuntimeHeadBound
import CompareProtocol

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

-- The Rust comparator can finish immediately or delegate a harder pair to
-- enter_heads. A delegated comparison needs its own typing rule.
inductive ComparisonExit where
  | complete (answer : Bool)
  | delegated (left right shared : Key)
  deriving DecidableEq

abbrev ComparisonState (σ : Type) := Option (Nat × σ)
abbrev SortCall (σ : Type) :=
  ComparisonState σ → Key → Key → ComparisonState σ × Except Unit Bool

def normalizedState (ids : List Key) (read : Reader) (actual : List DeclarationEntry)
    (ops : HeadMachine.Operations σ) (state : ComparisonState σ) (h : Key) :=
  state.bind (fun (budget,s) => HeadMachine.normalizeFinite ids read actual ops h budget s)

-- Only successful replays publish an arena state. A failed head read has
-- no subsequent operand or published heap in this observation.
def comparisonOps (read : Reader) (actual : List DeclarationEntry) (v : View ids)
    (ds : List (DeclRow (Fin ids.length))) (ops : HeadMachine.Operations σ)
    (sort : SortCall σ) (carrier : Key) :
    Omega.DriverFlow.CompareProgram.Ops (ComparisonState σ) Key Unit ComparisonExit where
  sort := sort
  equal := fun _ l r => equalRows v ds ⟨l,r,carrier⟩
  head := fun state h =>
    match normalizedState ids read actual ops state h with
    | none => (none,.error ())
    | some (out,left,last) => (some (left,last),.ok out)
  enter := fun state l r ty => (state,.ok (.delegated l r ty))
  complete := ComparisonExit.complete

abbrev compareQuery (read : Reader) (actual : List DeclarationEntry) (v : View ids)
    (ds : List (DeclRow (Fin ids.length))) (ops : HeadMachine.Operations σ)
    (sort : SortCall σ) (q : Query Key) (value : Key) (initial : ComparisonState σ) :=
  Omega.DriverFlow.CompareProgram.run (comparisonOps read actual v ds ops sort q.carrier)
    initial q.left q.right q.carrier value

theorem comparison_converts (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (prim : HeadMachine.PrimitiveReads read ops)
    (relevant : sort initial q.carrier value = (some (budget,s),.ok false))
    (success : compareQuery read actual v ds ops sort q value initial = (some (left,last),.ok (.complete true)))
    {I T : Tm n} (inferred : Reads read q.left (erase I)) (requested : Reads read q.right (erase T)) :
    Conv (signature (v.graph ds)) I T := by
  let actions := comparisonOps read actual v ds ops sort q.carrier
  change Omega.DriverFlow.CompareProgram.run actions _ _ _ _ _ = _ at success
  have sorted : actions.sort initial q.carrier value = (some (budget,s),.ok false) := relevant
  cases original : equalRows v ds ⟨q.left,q.right,q.carrier⟩ with
  | true =>
    have sameTree := unique_read inferred (equalRows_read live original requested)
    have eq : I = T := Option.some.inj (((scope_exact _ _ I).mpr rfl).symm.trans
      ((scope_exact _ _ T).mpr sameTree))
    exact ⟨T,eq ▸ .refl,.refl⟩
  | false =>
    rw [Omega.DriverFlow.CompareProgram.normalized actions _ _ _ _ _ sorted original] at success
    cases lrun : HeadMachine.normalizeFinite ids read actual ops q.left budget s with
    | none => simp [actions,comparisonOps,normalizedState,lrun] at success
    | some pair =>
      obtain ⟨l,remaining,mid⟩ := pair
      cases rrun : HeadMachine.normalizeFinite ids read actual ops q.right remaining mid with
      | none => simp [actions,comparisonOps,normalizedState,lrun,rrun] at success
      | some pair =>
        obtain ⟨r,b,t⟩ := pair
        cases eq : equalRows v ds ⟨l,r,q.carrier⟩ with
        | false => simp [actions,comparisonOps,normalizedState,lrun,rrun,eq] at success
        | true =>
          exact returned_heads_convert live packed (HeadMachine.finite_returned prim lrun)
            (HeadMachine.finite_returned prim rrun) eq inferred requested

def headStructural (p : Host B Locals Key) (read : Reader) (actual : List DeclarationEntry)
    (v : View ids) (ds : List (DeclRow (Fin ids.length))) (ops : HeadMachine.Operations σ)
    (sort : List B → SortCall σ) : Host B Locals Key :=
  {p with observed := fun ctx q yes => p.observed ctx q yes ∧ (yes = true →
    ∃ initial value budget s left last, sort ctx initial q.carrier value = (some (budget,s),.ok false) ∧
      compareQuery read actual v ds ops (sort ctx) q value initial = (some (left,last),.ok (.complete true)))}

theorem checked_returned_heads (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (prim : HeadMachine.PrimitiveReads read ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx goal))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx w))
    (empty : p.context ctx = ⟨0,.empty⟩) (requested : Reads read goal (erase T))
    (exec : Exec (headStructural p read actual v ds ops sort)
      (.ready (ordinary (headStructural p read actual v ds ops sort) ctx w goal) ctx initial) final hist)
    (fresh : ∀ e ∈ hist, RecordedRequest v ds limit scopes e.request ∧
      RecordedTyping ids read (signature (v.graph ds)) e.request.context e.request.term e.child) :
    CheckedAt read (signature (v.graph ds)) w T := by
  obtain ⟨_,k,_,_,typed,_,_,matched⟩ :=
    physical_children (p := headStructural p read actual v ds ops sort) live past goalRequest witnessRequest exec fresh
  rw [show (headStructural p read actual v ds ops sort).context ctx = ⟨0,.empty⟩ from empty] at typed
  obtain ⟨t,I,termRead,typeRead,synth⟩ := typed
  obtain ⟨_,_,_,_,_,_,relevant,comparison⟩ := matched rfl
  exact ⟨k,I,⟨t,I,termRead,typeRead,synth⟩,typeRead,
    comparison_converts live packed prim relevant comparison typeRead requested⟩

-- An ordinary signature sort uses the same bounded evaluator as comparison.
-- Its successful state records the remaining budget and the heap after reduction.
abbrev SortInference (σ : Type) :=
  List DeclarationEntry → Nat → Key → ComparisonState σ → Option Key × ComparisonState σ

def sortPhases (ids : List Key) (read : Reader) (ops : HeadMachine.Operations σ)
    (infer : SortInference σ) : SortCallback.Phases (ComparisonState σ) where
  infer := infer
  normalize := fun pre h state =>
    match normalizedState ids read pre ops state h with
    | none => (none,none)
    | some (k,left,last) => (some k,some (left,last))

theorem signature_sorts {ops : HeadMachine.Operations σ} {infer : SortInference σ}
    (prim : HeadMachine.PrimitiveReads read ops)
    (inference : ∀ {pre ds h s k mid}, projectDeclarations v pre = some ds →
      infer pre 0 h s = (some k,mid) → PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h k) :
    SortCallback.Evidence read v (sortPhases ids read ops infer) := by
  refine ⟨inference,?_⟩
  intro pre ds k mid head last _ ok
  cases mid with
  | none => simp [sortPhases,normalizedState] at ok
  | some state =>
    obtain ⟨budget,s⟩ := state
    cases run : HeadMachine.normalizeFinite ids read pre ops k budget s with
    | none => simp [sortPhases,normalizedState,run] at ok
    | some result =>
      obtain ⟨out,rem,t⟩ := result
      simp [sortPhases,normalizedState,run] at ok
      exact ok.1 ▸ HeadMachine.finite_returned prim run

-- Authorization starts from the submitted witness and requested goal. The
-- matched heads only justify the change of type after witness inference.
theorem authorized_returned_heads (live : reindex read ids = some v) (actual : List DeclarationEntry)
    (decls : projectDeclarations v actual = some ds)
    (ops : HeadMachine.Operations σ) (infer : SortInference σ)
    (inference : ∀ {pre ds h s k mid}, projectDeclarations v pre = some ds →
      infer pre 0 h s = (some k,mid) → PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h k)
    (bodies : ∀ {pre ds h ty s last}, projectDeclarations v pre = some ds →
      checkBody pre 0 h ty s = (true,last) →
      ∃ T : Tm 0, Reads read ty (erase T) ∧ CheckedAt read (signature (v.graph ds)) h T)
    (prior : SignatureLoop.Accepted (SortCallback.operations read (sortPhases ids read ops infer) checkBody) pre)
    (signatureRun : SignatureLoop.extendSignature (SortCallback.operations read (sortPhases ids read ops infer) checkBody) pre added state =
      some (.accepted actual last))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (prim : HeadMachine.PrimitiveReads read ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx ids[e.val]))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx ids[h.val]))
    (empty : p.context ctx = ⟨0,.empty⟩)
    (exec : Exec (headStructural p read actual v ds ops sort)
      (.ready (ordinary (headStructural p read actual v ds ops sort) ctx ids[h.val] ids[e.val]) ctx initial) final hist)
    (writes : ∀ z ∈ hist, RecordedRequest v ds limit scopes z.request ∧
      ∃ i j : Fin ids.length, ids[i.val] = z.request.term ∧ ids[j.val] = z.child ∧
        WriteRead (v.graph ds) (fun q r => PhysicalReplace read
          ids[(selectedBody q).val] ids[(selectedArgument q).val] ids[r.val]) z.request.context i j)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  have calls := SortCallback.signature_calls live (signature_sorts prim inference) bodies
  have good := (SignatureLoop.extend_signature_formed live calls prior signatureRun decls).2
  have fresh (z) (mem : z ∈ hist) := recorded_ordinary_write live ds (writes z mem)
  obtain ⟨_,I,typed,inferred,cv⟩ := checked_returned_heads live decls prim past goalRequest witnessRequest empty requested exec fresh
  exact authorized_physical_typing live actual decls good h e I T inferred requested cv
    (p.request ctx ids[h.val]) rfl empty (empty ▸ typed)
    ((key_report_iff live decls (heapRoots [] h e)).mp (completed_physical_report walk)) grants policy

#print axioms returned_heads_convert
#print axioms signature_sorts
#print axioms comparison_converts
#print axioms checked_returned_heads
#print axioms authorized_returned_heads
end Omega.Strengthening.Runtime.Root
