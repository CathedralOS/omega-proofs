import RuntimePiComparison
import SignatureEntries
import MatchedWrites
import CheckFormedEffects

namespace Omega.Strengthening.Runtime.SignatureInvocations
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles
open Omega.DriverFlow.RootCheck
open Omega.DriverFlow.Application (selectedBody selectedArgument)

abbrev State (σ : Type) := Root.ComparisonState σ

-- A public leaf call bypasses the inference cache. Compound calls enter the
-- judgment driver with a fresh table. Both paths keep the caller's arena.
structure Calls (σ : Type) where
  insertSort : Nat → σ → Option (Key × σ)
  compound : List DeclarationEntry → Key → State σ → Option Key × State σ
  checkBody : List DeclarationEntry → Nat → Key → Key → State σ → Bool × State σ

def leaf (ops : HeadMachine.Operations σ) (calls : Calls σ) (pre : List DeclarationEntry)
    (row : TermRow Key) (budget : Nat) (s : σ) : Option Key × State σ :=
  match row with
  | .sort l =>
    if l < 2^32-1 then
      match calls.insertSort (l+1) s with
      | some (out,last) => (some out,some (budget,last))
      | none => (none,none)
    else (none,none)
  | .constant i =>
    match pre[i]? with
    | some e =>
      if e.ordinary && e.levelArity == 0 then
        let (out,last) := ops.instantiateEmpty e.type s
        (out,some (budget,last))
      else (none,none)
    | none => (none,none)
  | _ => (none,none)

def infer (read : Reader) (ops : HeadMachine.Operations σ) (calls : Calls σ) : Root.SortInference σ :=
  fun pre arity h state =>
    match arity,state,read h with
    | 0,some (budget,s),some row =>
      match PublicEntry.route row with
      | .direct => leaf ops calls pre row budget s
      | .scheduled => calls.compound pre h state
    | _,_,_ => (none,none)

theorem public_routes (row : TermRow Key) : PublicEntry.route row = match row with
    | .apply .. | .pi .. | .lambda .. => .scheduled
    | _ => .direct := by cases row <;> rfl

#print axioms public_routes

variable {read : Reader} {ids : List Key} {v : View ids}

-- Fresh leaf writes are checked at the returned generational key. A name
-- must return the selected declaration's type even when its body is live.
def sortResult (ids : List Key) (read : Reader) (l : Nat) (out : Key) : Bool :=
  decide (l < 2^32-1) && ids.contains out && BetaReadback.follows read out (.univ (l+1))

def nameResult (ids : List Key) (ds : List (DeclRow (Fin ids.length))) (ordinal : Nat) (out : Key) : Bool :=
  match ds[ordinal]? with
  | some r => decide (ids[r.type.val] = out)
  | none => false

-- Public compound inference clones the empty context, starts a fresh cache
-- and returns its remaining normalization budget and mutated arena.
structure InferenceCall (read : Reader) (v : View ids) (pre : List DeclarationEntry)
    (ds : List (DeclRow (Fin ids.length))) (subject out : Key) (start finish : State σ) where
  ops : RecursiveInference.Operations (σ × Table Key)
  cache : LeafCache.Primitives (Nat × σ)
  effects : RecursiveInference.Effects read v pre ds ops
  limit : Nat
  session : ScopeSession.State
  events : List ScopeSession.Event
  trace : ScopeSession.Run [] session events
  primitives : RecursiveInference.CacheChanges read v ds limit (ScopeHistory.registry v ds [] session.edges) ops cache
  depth : Nat
  budget : Nat
  heap : σ
  initial : start = some (budget,heap)
  remaining : Nat
  afterHeap : σ
  table : Table Key
  ran : RecursiveInference.scopeReplay read ids pre ops cache (SessionInference.occurred events) depth [] subject (budget,heap,fun _ => none) =
    some (out,remaining,afterHeap,table)
  returned : finish = some (remaining,afterHeap)

theorem inferred_type (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (invoked : Nonempty (InferenceCall read v pre ds h out start finish)) :
    PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h out := by
  obtain ⟨call⟩ := invoked
  exact (SessionInference.inferred live packed call.trace call.effects call.primitives (hs:=[]) rfl call.ran).2.1

def BodyRun (read : Reader) (pre : List DeclarationEntry) (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (ops : HeadMachine.Operations σ) (B : Type) (w goal : Key) : Prop :=
  ∃ (p : Host Key Locals Key), ∃ sort, ∃ phases : Omega.DriverFlow.PiProgram.Calls (State σ) Key B,
    ∃ limit scopes final hist events,
    p.context [] = ⟨0,.empty⟩ ∧ RecordedRequest v ds limit scopes (p.request [] goal) ∧
    RecordedRequest v ds limit scopes (p.request [] w) ∧
    CallTrace.Execution (Root.piObserved p read pre v ds ops sort phases)
      (.ready (ordinary (Root.piObserved p read pre v ds ops sort phases) [] w goal) [] (fun _ => none)) final hist events ∧
    MatchedWrites.Returns read v pre ds limit scopes (fun _ => none) events

theorem body_checked (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) (invoked : BodyRun read pre v ds ops B w goal) :
    ∃ T : Tm 0, Reads read goal (erase T) ∧ CheckedAt read (signature (v.graph ds)) w T := by
  obtain ⟨p,sort,phases,_,_,_,_,_,empty,wanted,witness,trace,returns⟩ := invoked
  obtain ⟨ran,_,writes⟩ := MatchedWrites.from_execution live packed trace .empty returns
  obtain ⟨_,k,_,typedGoal,typedWitness,_,matched⟩ :=
    Root.physical_children (p:=Root.piObserved p read pre v ds ops sort phases)
      live .empty wanted witness ran writes
  change PhysicalTyping read _ (p.context []) goal _ at typedGoal
  change PhysicalTyping read _ (p.context []) w k at typedWitness
  rw [empty] at typedGoal typedWitness
  obtain ⟨T,_,goalRead,_,_⟩ := typedGoal
  obtain ⟨t,I,wRead,iRead,synth⟩ := typedWitness
  obtain ⟨_,_,_,receipt⟩ := matched.2 rfl
  exact ⟨T,goalRead,k,I,⟨t,I,wRead,iRead,synth⟩,iRead,
    Root.pi_receipt_converts live packed prim receipt iRead goalRead⟩

structure InferenceEvidence (read : Reader) (v : View ids) (calls : Calls σ) : Prop where
  inserted : ∀ {l s h last}, calls.insertSort l s = some (h,last) → read h = some (.sort l)
  scheduled : ∀ {pre ds h state out last}, projectDeclarations v pre = some ds →
    calls.compound pre h state = (some out,last) → Nonempty (InferenceCall read v pre ds h out state last)

structure Evidence (read : Reader) (v : View ids) (ops : HeadMachine.Operations σ) (calls : Calls σ)
    (B : Type) extends InferenceEvidence read v calls where
  checked : ∀ {pre ds w goal state last}, projectDeclarations v pre = some ds →
    calls.checkBody pre 0 w goal state = (true,last) → BodyRun read pre v ds ops B w goal

inductive LeafReturn (read : Reader) (pre : List DeclarationEntry) : TermRow Key → Key → Prop where
  | successor : l < 2^32-1 → read out = some (.sort (l+1)) → LeafReturn read pre (.sort l) out
  | name {i : Nat} {e : DeclarationEntry} : pre[i]? = some e → e.type = out → LeafReturn read pre (.constant i) out

theorem leaf_return {calls : Calls σ} {ops : HeadMachine.Operations σ} (prim : HeadMachine.PrimitiveReads read ops)
    (inserted : ∀ {l s h last}, calls.insertSort l s = some (h,last) → read h = some (.sort l))
    (ok : leaf ops calls pre row budget s = (some out,last)) : LeafReturn read pre row out := by
  cases row with
  | sort l =>
    by_cases room : l < 2^32-1
    · cases ins : calls.insertSort (l+1) s with
      | none => simp [leaf,room,ins] at ok
      | some result =>
        obtain ⟨k,t⟩ := result
        simp [leaf,room,ins] at ok
        exact .successor room (ok.1 ▸ inserted ins)
    · simp [leaf,room] at ok
  | constant i =>
    cases hit : pre[i]? with
    | none => simp [leaf,hit] at ok
    | some e =>
      cases inst : ops.instantiateEmpty e.type s with | mk k next =>
        cases k with
        | none => simp [leaf,hit,inst] at ok; split at ok <;> simp_all
        | some result =>
          by_cases valid : e.ordinary && e.levelArity == 0
          · simp [leaf,hit,valid,inst] at ok
            exact .name hit (by simpa only [← ok.1] using (prim.emptyLevels inst).symm)
          · simp [leaf,hit,valid] at ok
  | _ => simp [leaf] at ok

private theorem leaf_effect_typed (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (ctx : Locals) (source : read h = some row) (effect : LeafReturn read pre row out) :
    PhysicalTyping read (signature (v.graph ds)) ctx h out := by
  cases effect with
  | @successor l _ _ next =>
    refine ⟨.univ l,.univ (l+1),?_,?_,.sort⟩
    · exact .univ source
    · exact .univ next
  | name hit result => exact named_result live packed hit (.const source) _ (fun _ rd => result ▸ rd)

private theorem leaf_typed (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) (ev : InferenceEvidence read v calls)
    (source : read h = some row) (ok : leaf ops calls pre row budget s = (some out,last)) :
    PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h out := by
  exact leaf_effect_typed live packed _ source (leaf_return prim ev.inserted ok)

-- The miss and the later hit use the physical key returned by the leaf. The
-- receiving request can have different binders when the compiled cache key is shared.
theorem leaf_miss_then_hit (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (src : RecordedRequest v ds limit scopes a) (dst : RecordedRequest v ds limit scopes b)
    (key : a.key = b.key) (source : read a.term = some row) (tracked : out ∈ ids)
    (effect : LeafReturn read pre row out) :
    ∃ table, Run Compiled.operands Omega.DriverFlow.Compiled.program ⟨.infer a,[],fun _ => none⟩ ⟨.inferred out,[],table⟩ [⟨a,out⟩] ∧
      Run Compiled.operands Omega.DriverFlow.Compiled.program ⟨.infer b,[],table⟩ ⟨.inferred out,[],table⟩ [] ∧
      PhysicalTyping read (signature (v.graph ds)) b.context b.term out := by
  have typed := leaf_effect_typed live packed a.context source effect
  have miss := Compiled.miss_path (tail:=[]) (q:=a) (initial:=fun _ => none) rfl out
  have found : put (fun _ => none) a.key out b.key = some out := by simp [put,key]
  have hit := Compiled.hit_path (tail:=[]) (q:=b) found
  have past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read (put (fun _ => none) a.key out) := by
    apply PhysicalHistory.run PhysicalHistory.empty miss
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨src,tracked,typed⟩
  exact ⟨_,miss,hit,arena_handle_return live past dst hit (by intro _ h; contradiction)⟩

theorem public_inference (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) (ev : InferenceEvidence read v calls)
    (ok : infer read ops calls pre 0 h state = (some out,last)) :
    PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h out := by
  cases state with
  | none => simp [infer] at ok
  | some st =>
    obtain ⟨budget,s⟩ := st
    cases src : read h with
    | none => simp [infer,src] at ok
    | some row =>
      cases rt : PublicEntry.route row with
      | direct => exact leaf_typed live packed prim ev src (by simpa [infer,src,rt] using ok)
      | scheduled => exact inferred_type live packed (ev.scheduled packed (by simpa [infer,src,rt] using ok))

def operations (ids : List Key) (read : Reader) (ops : HeadMachine.Operations σ) (calls : Calls σ) :=
  SortCallback.operations read (Root.sortPhases ids read ops (infer read ops calls)) calls.checkBody

theorem signature_formed (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) (ev : Evidence read v ops calls B)
    (prior : SignatureLoop.Accepted (operations ids read ops calls) pre)
    (checked : SignatureLoop.extendSignature (operations ids read ops calls) pre added state = some (.accepted actual last)) :
    GoodSig (signature (v.graph ds)) := by
  have sorts := Root.signature_sorts (v:=v) prim (fun packed ok => public_inference live packed prim ev.toInferenceEvidence ok)
  have sound := SortCallback.signature_calls live sorts (fun packed ok => body_checked live packed prim (ev.checked packed ok))
  exact (SignatureLoop.extend_signature_formed live sound prior checked packed).2

-- Both declaration checking and the caller's final request enter the same compiled
-- Check operation. Running out of the projected depth or reaching an unsupported row
-- refuses the request; a completed mismatch retains the state supplied by the driver.
abbrev CheckOperations (σ : Type) := List DeclarationEntry → Omega.DriverFlow.CheckFormed.Ops (Nat × σ) Key Nat

-- Resolve exactly the declarations visible at this call. If a prefix cannot be
-- represented, even the first required inference (formation of the goal) refuses.
def physicalChecks (read : Reader) (v : View ids)
    (core : List DeclarationEntry → RecursiveInference.Operations σ)
    (inference : List DeclarationEntry → CheckFormedEffects.Infer σ) : CheckOperations σ := fun pre =>
  let rows := projectDeclarations v pre
  CheckFormedEffects.ops read pre v (rows.getD []) (core pre)
    (fun st xs h => rows.bind fun _ => inference pre st xs h)

theorem physical_effects (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : RecursiveInference.Effects read v pre ds (core pre))
    (inferred : ∀ {n} {Γ : Ctx n} {xs h st k later}, CheckFormedSound.Bound read xs Γ →
      inference pre st xs h = some (k,later) → PhysicalTyping read (signature (v.graph ds)) ⟨n,Γ⟩ h k) :
    CheckFormedSound.Effects read (signature (v.graph ds)) (physicalChecks read v core inference pre) := by
  simpa only [physicalChecks,packed,Option.getD_some,Option.bind_some] using
    CheckFormedEffects.effects live packed prim inferred

def formedBody (p : CheckOperations σ) (depth : Nat) (pre : List DeclarationEntry)
    (arity : Nat) (w goal : Key) (start : State σ) : Bool × State σ :=
  if arity != 0 then (false,none) else
    match start with
    | none => (false,none)
    | some initial =>
      match Omega.DriverFlow.CheckFormed.run (p pre) depth [] w goal initial with
      | some (.checked _,last) => (true,some last)
      | some (.mismatch _ _,last) => (false,some last)
      | none => (false,none)

theorem formed_body_checked (effects : CheckFormedSound.Effects read sig (p pre))
    (ran : formedBody p depth pre 0 w goal start = (true,last)) :
    CheckedHandles read sig w goal := by
  cases start with
  | none => simp [formedBody] at ran
  | some initial =>
    cases h : Omega.DriverFlow.CheckFormed.run (p pre) depth [] w goal initial with
    | none => simp [formedBody,h] at ran
    | some pair =>
      obtain ⟨out,finish⟩ := pair
      cases out with
      | mismatch => simp [formedBody,h] at ran
      | checked ys => exact CheckFormedSound.checked effects .empty h

def formedOperations (ids : List Key) (read : Reader) (ops : HeadMachine.Operations σ) (calls : Calls σ)
    (checking : CheckOperations σ) (depth : Nat) :=
  SortCallback.operations read (Root.sortPhases ids read ops (infer read ops calls)) (formedBody checking depth)

theorem formed_signature (live : reindex read ids = some v) (packed : projectDeclarations v actual = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) (ev : InferenceEvidence read v calls)
    (effects : ∀ {priorRows rows}, projectDeclarations v priorRows = some rows →
      CheckFormedSound.Effects read (signature (v.graph rows)) (checking priorRows))
    (prior : SignatureLoop.Accepted (formedOperations ids read ops calls checking depth) pre)
    (checked : SignatureLoop.extendSignature (formedOperations ids read ops calls checking depth) pre added state =
      some (.accepted actual last)) : GoodSig (signature (v.graph ds)) := by
  have sorts := Root.signature_sorts (v:=v) prim (fun packed ok => public_inference live packed prim ev ok)
  have sound := SortCallback.semantic_calls (checkBody:=formedBody checking depth) live sorts
    (fun packed ok => formed_body_checked (effects packed) ok)
  exact (SignatureLoop.extend_signature_formed live sound prior checked packed).2

-- Grant discovery still starts at both exact physical keys. Lambda checking can
-- establish the ordinary judgment without synthesizing a physical Pi for the witness.
theorem authorized_formed (live : reindex read ids = some v) (actual : List DeclarationEntry)
    (decls : projectDeclarations v actual = some ds)
    (ops : HeadMachine.Operations σ) (calls : Calls σ) (checking : CheckOperations σ)
    (prim : HeadMachine.PrimitiveReads read ops) (ev : InferenceEvidence read v calls)
    (effects : ∀ {priorRows rows}, projectDeclarations v priorRows = some rows →
      CheckFormedSound.Effects read (signature (v.graph rows)) (checking priorRows))
    (prior : SignatureLoop.Accepted (formedOperations ids read ops calls checking depth) pre)
    (signatureRun : SignatureLoop.extendSignature (formedOperations ids read ops calls checking depth) pre added state =
      some (.accepted actual last))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (root : formedBody checking rootDepth actual 0 ids[h.val] ids[e.val] start = (true,finish))
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  exact authorized_checked_handles live actual decls (formed_signature live decls prim ev effects prior signatureRun)
    h e T requested (formed_body_checked (effects decls) root)
    ((key_report_iff live decls (heapRoots [] h e)).mp (completed_physical_report walk)) grants policy

theorem authorized_logged (live : reindex read ids = some v) (actual : List DeclarationEntry)
    (decls : projectDeclarations v actual = some ds)
    (formed : GoodSig (signature (v.graph ds)))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (prim : HeadMachine.PrimitiveReads read ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx ids[e.val]))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx ids[h.val]))
    (empty : p.context ctx = ⟨0,.empty⟩)
    (trace : CallTrace.Execution (Root.piObserved p read actual v ds ops sort phases)
      (.ready (ordinary (Root.piObserved p read actual v ds ops sort phases) ctx ids[h.val] ids[e.val]) ctx initial) final hist events)
    (returns : MatchedWrites.Returns read v actual ds limit scopes initial events)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  obtain ⟨exec,_,writes⟩ := MatchedWrites.from_execution live decls trace past returns
  obtain ⟨_,I,typed,inferred,cv⟩ := Root.checked_pi_receipt live decls prim past goalRequest
    witnessRequest empty requested exec writes
  exact authorized_physical_typing live actual decls formed h e I T inferred requested cv
    (p.request ctx ids[h.val]) rfl empty (empty ▸ typed)
    ((key_report_iff live decls (heapRoots [] h e)).mp (completed_physical_report walk)) grants policy

theorem authorized (live : reindex read ids = some v) (actual : List DeclarationEntry)
    (decls : projectDeclarations v actual = some ds)
    (ops : HeadMachine.Operations σ) (calls : Calls σ) (ev : Evidence read v ops calls β)
    (prior : SignatureLoop.Accepted (operations ids read ops calls) pre)
    (signatureRun : SignatureLoop.extendSignature (operations ids read ops calls) pre added state =
      some (.accepted actual last))
    (h e : Fin ids.length) (T : Tm 0) (requested : Reads read ids[e.val] (erase T))
    (prim : HeadMachine.PrimitiveReads read ops)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (goalRequest : RecordedRequest v ds limit scopes (p.request ctx ids[e.val]))
    (witnessRequest : RecordedRequest v ds limit scopes (p.request ctx ids[h.val]))
    (empty : p.context ctx = ⟨0,.empty⟩)
    (trace : CallTrace.Execution (Root.piObserved p read actual v ds ops sort phases)
      (.ready (ordinary (Root.piObserved p read actual v ds ops sort phases) ctx ids[h.val] ids[e.val]) ctx initial) final hist events)
    (returns : MatchedWrites.Returns read v actual ds limit scopes initial events)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  exact authorized_logged live actual decls (signature_formed live decls prim ev prior signatureRun)
    h e T requested prim past goalRequest witnessRequest empty trace returns walk grants policy

#print axioms leaf_return
#print axioms leaf_miss_then_hit
#print axioms authorized
#print axioms authorized_logged
#print axioms physical_effects
#print axioms formed_body_checked
#print axioms formed_signature
#print axioms authorized_formed
#print axioms inferred_type
#print axioms body_checked
#print axioms public_inference
#print axioms signature_formed
end Omega.Strengthening.Runtime.SignatureInvocations
