import RuntimePiComparison
import SignatureEntries
import VariableWrites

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

-- Compound writes carry the rule for their checked children. The leaf cases
-- below derive their rules from the rows or binding selected at the write.
def OrdinaryWrite (v : View ids) (ds : List (DeclRow (Fin ids.length))) (read : Reader)
    (z : Write Locals Key) : Prop :=
  ∃ i j : Fin ids.length, ids[i.val] = z.request.term ∧ ids[j.val] = z.child ∧
    WriteRead (v.graph ds) (fun q r => PhysicalReplace read
      ids[(selectedBody q).val] ids[(selectedArgument q).val] ids[r.val]) z.request.context i j

-- Fresh leaf writes are checked at the returned generational key. A name
-- must return the selected declaration's type even when its body is live.
def sortResult (ids : List Key) (read : Reader) (l : Nat) (out : Key) : Bool :=
  decide (l < 2^32-1) && ids.contains out && BetaReadback.follows read out (.univ (l+1))

def nameResult (ids : List Key) (ds : List (DeclRow (Fin ids.length))) (ordinal : Nat) (out : Key) : Bool :=
  match ds[ordinal]? with
  | some r => decide (ids[r.type.val] = out)
  | none => false

def Writes (v : View ids) (ds : List (DeclRow (Fin ids.length))) (read : Reader)
    (limit : Nat) (scopes : Nat → Option Locals) (hist : List (Write Locals Key)) : Prop :=
  ∀ z ∈ hist, RecordedRequest v ds limit scopes z.request ∧
    match read z.request.term with
    | some (.variable index) => VariableWrites.FreshVariable (read:=read) v ds z index
    | some (.sort l) => sortResult ids read l z.child = true
    | some (.constant i) => nameResult ids ds i z.child = true
    | _ => OrdinaryWrite v ds read z

private theorem ordinary_write (live : reindex read ids = some v) (formed : allRead (v.graph ds) = true)
    (writes : Writes v ds read limit scopes hist)
    (z : Write Locals Key) (member : z ∈ hist) :
    RecordedRequest v ds limit scopes z.request ∧ OrdinaryWrite v ds read z := by
  obtain ⟨request,event⟩ := writes z member
  refine ⟨request,?_⟩
  split at event
  · rename_i idx row
    obtain ⟨hs,i,j,stored,subject,out,ctx,bound,position,⟨ret⟩⟩ := event
    rw [← subject] at row
    rw [← out] at ret
    exact ⟨i,j,subject,out,VariableWrites.variable_write live ds hs i j ctx row bound position ret⟩
  · rename_i l row
    simp only [sortResult,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at event
    obtain ⟨i,ranked,_⟩ := request
    have subject := rank_sound ranked
    have lt := List.idxOf_lt_length_iff.mpr event.1.2
    let j : Fin ids.length := ⟨ids.idxOf z.child,lt⟩
    have child : ids[j.val] = z.child := List.getElem_idxOf lt
    have source : Reads read ids[i.val] (erase (Tm.univ (n:=0) l)) := .univ (subject ▸ row)
    have result : Reads read ids[j.val] (erase (Tm.univ (n:=0) (l+1))) := child ▸ BetaReadback.follows_iff.mp event.2
    cases read_exact.mp ((physical_readback live ds i _).mp source)
    cases read_exact.mp ((physical_readback live ds j _).mp result)
    exact ⟨i,j,subject,child,.leaf (.sortType l (by assumption) (by assumption))⟩
  · rename_i ordinal row
    cases found : ds[ordinal]? with
    | none => simp [nameResult,found] at event
    | some r =>
      have child : ids[r.type.val] = z.child := by simpa [nameResult,found] using event
      have total := List.all_eq_true.mp formed r (List.mem_of_getElem? found)
      obtain ⟨d,decoded⟩ := Option.isSome_iff_exists.mp total
      obtain ⟨i,ranked,_⟩ := request
      have subject := rank_sound ranked
      have source : Reads read ids[i.val] (erase (Tm.const (n:=0) ordinal)) := .const (subject ▸ row)
      cases read_exact.mp ((physical_readback live ds i _).mp source)
      exact ⟨i,r.type,subject,child,.leaf (.constant ordinal r d (by assumption) found decoded rfl)⟩
  · exact event

def Inferred (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length))) (subject out : Key) : Prop :=
  ∃ (q : Request Locals Key), ∃ limit scopes final hist,
    q.term = subject ∧ q.context = ⟨0,.empty⟩ ∧ RecordedRequest v ds limit scopes q ∧
    Run Compiled.operands Omega.DriverFlow.Compiled.program ⟨.infer q,[],fun _ => none⟩ ⟨.inferred out,[],final⟩ hist ∧
    Writes v ds read limit scopes hist

theorem inferred_type (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (invoked : Inferred read v ds h out) :
    PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h out := by
  obtain ⟨q,_,_,_,_,rfl,empty,wanted,ran,fresh⟩ := invoked
  exact empty ▸ arena_handle_return live .empty wanted ran (fun w hw => recorded_ordinary_write live ds (ordinary_write live (projected_declarations packed).2 fresh w hw))

def BodyRun (read : Reader) (pre : List DeclarationEntry) (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (ops : HeadMachine.Operations σ) (B : Type) (w goal : Key) : Prop :=
  ∃ (p : Host Key Locals Key), ∃ sort, ∃ phases : Omega.DriverFlow.PiProgram.Calls (State σ) Key B,
    ∃ limit scopes final hist,
    p.context [] = ⟨0,.empty⟩ ∧ RecordedRequest v ds limit scopes (p.request [] goal) ∧
    RecordedRequest v ds limit scopes (p.request [] w) ∧
    Exec (Root.piObserved p read pre v ds ops sort phases)
      (.ready (ordinary (Root.piObserved p read pre v ds ops sort phases) [] w goal) [] (fun _ => none)) final hist ∧
    Writes v ds read limit scopes hist

theorem body_checked (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) (invoked : BodyRun read pre v ds ops B w goal) :
    ∃ T : Tm 0, Reads read goal (erase T) ∧ CheckedAt read (signature (v.graph ds)) w T := by
  obtain ⟨p,sort,phases,_,_,_,_,empty,wanted,witness,ran,writes⟩ := invoked
  obtain ⟨_,k,_,typedGoal,typedWitness,_,matched⟩ :=
    Root.physical_children (p:=Root.piObserved p read pre v ds ops sort phases)
      live .empty wanted witness ran (fun z hz => recorded_ordinary_write live ds (ordinary_write live (projected_declarations packed).2 writes z hz))
  change PhysicalTyping read _ (p.context []) goal _ at typedGoal
  change PhysicalTyping read _ (p.context []) w k at typedWitness
  rw [empty] at typedGoal typedWitness
  obtain ⟨T,_,goalRead,_,_⟩ := typedGoal
  obtain ⟨t,I,wRead,iRead,synth⟩ := typedWitness
  obtain ⟨_,_,_,receipt⟩ := matched.2 rfl
  exact ⟨T,goalRead,k,I,⟨t,I,wRead,iRead,synth⟩,iRead,
    Root.pi_receipt_converts live packed prim receipt iRead goalRead⟩

structure Evidence (read : Reader) (v : View ids) (ops : HeadMachine.Operations σ) (calls : Calls σ)
    (B : Type) : Prop where
  inserted : ∀ {l s h last}, calls.insertSort l s = some (h,last) → read h = some (.sort l)
  scheduled : ∀ {pre ds h state out last}, projectDeclarations v pre = some ds →
    calls.compound pre h state = (some out,last) → Inferred read v ds h out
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

private theorem leaf_typed (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) (ev : Evidence read v ops calls B)
    (source : read h = some row) (ok : leaf ops calls pre row budget s = (some out,last)) :
    PhysicalTyping read (signature (v.graph ds)) ⟨0,.empty⟩ h out := by
  cases leaf_return prim ev.inserted ok with
  | @successor l _ _ next =>
    refine ⟨.univ l,.univ (l+1),?_,?_,.sort⟩
    · exact .univ source
    · exact .univ next
  | name hit result => exact named_result live packed hit (.const source) _ (fun _ rd => result ▸ rd)

-- The miss and the later hit use the physical key returned by the leaf. The
-- receiving request can have different binders when the compiled cache key is shared.
theorem leaf_miss_then_hit (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (src : RecordedRequest v ds limit scopes a) (dst : RecordedRequest v ds limit scopes b)
    (key : a.key = b.key) (source : read a.term = some row) (tracked : out ∈ ids)
    (effect : LeafReturn read pre row out) :
    ∃ table, Run Compiled.operands Omega.DriverFlow.Compiled.program ⟨.infer a,[],fun _ => none⟩ ⟨.inferred out,[],table⟩ [⟨a,out⟩] ∧
      Run Compiled.operands Omega.DriverFlow.Compiled.program ⟨.infer b,[],table⟩ ⟨.inferred out,[],table⟩ [] ∧
      PhysicalTyping read (signature (v.graph ds)) b.context b.term out := by
  have writes : Writes v ds read limit scopes [⟨a,out⟩] := by
    intro w mem
    simp only [List.mem_singleton] at mem
    subst w
    refine ⟨src,?_⟩
    simp only [source]
    cases effect with
    | successor room next =>
      simp only [sortResult,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
      exact ⟨⟨room,tracked⟩,BetaReadback.follows_iff.mpr (.univ next)⟩
    | name hit same =>
      obtain ⟨r,slot,ty⟩ := projected_entry packed hit
      simp [nameResult,slot,ty,same]
  have miss := Compiled.miss_path (tail:=[]) (q:=a) (initial:=fun _ => none) rfl out
  have found : put (fun _ => none) a.key out b.key = some out := by simp [put,key]
  have hit := Compiled.hit_path (tail:=[]) (q:=b) found
  have past := PhysicalHistory.run PhysicalHistory.empty miss (fun z hz =>
    recorded_ordinary_write live ds (ordinary_write live (projected_declarations packed).2 writes z hz))
  exact ⟨_,miss,hit,arena_handle_return live past dst hit (by intro _ h; contradiction)⟩

theorem public_inference (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (prim : HeadMachine.PrimitiveReads read ops) (ev : Evidence read v ops calls B)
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
  have sorts := Root.signature_sorts (v:=v) prim (fun packed ok => public_inference live packed prim ev ok)
  have sound := SortCallback.signature_calls live sorts (fun packed ok => body_checked live packed prim (ev.checked packed ok))
  exact (SignatureLoop.extend_signature_formed live sound prior checked packed).2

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
    (exec : Exec (Root.piObserved p read actual v ds ops sort phases)
      (.ready (ordinary (Root.piObserved p read actual v ds ops sort phases) ctx ids[h.val] ids[e.val]) ctx initial) final hist)
    (writes : Writes v ds read limit scopes hist)
    (walk : Omega.Closure.Run (physicalNext read actual) [] (heapRoots [] ids[h.val] ids[e.val]) out)
    (grants : List Nat) (policy : (out.filterMap (onlyOpaque (physicalRows actual))).all (fun i => grants.contains i) = true) :
    ∃ t : Tm 0, Reads read ids[h.val] (erase t) ∧ ∃ allowed, GoodSig allowed ∧ Checks allowed .empty t T ∧
      ∀ i d, allowed i = some d → d.body = none → i ∈ grants := by
  have formed := signature_formed live decls prim ev prior signatureRun
  exact Root.authorized_pi_receipt live actual decls formed h e T requested prim past
    goalRequest witnessRequest empty exec (ordinary_write live (projected_declarations decls).2 writes) walk grants policy

#print axioms leaf_return
#print axioms leaf_miss_then_hit
#print axioms authorized
#print axioms inferred_type
#print axioms body_checked
#print axioms public_inference
#print axioms signature_formed
end Omega.Strengthening.Runtime.SignatureInvocations
