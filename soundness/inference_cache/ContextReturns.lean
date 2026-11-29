import ReturnSequence
import VariableWrites

namespace Omega.Strengthening.Runtime.ContextReturns
open ArenaGrants StoredGraph CacheScope.Session ReturnSequence VariableWrites
open Omega.DriverFlow.Handles

-- A mode records which typing theorem the writer actually established.
-- Neither the cache scope number nor an empty binding vector selects it.
inductive Mode | uniform | bound deriving DecidableEq

structure Saved where
  bindings : List Key
  result : Key
  mode : Mode

abbrev Cache := Nat × Key → Option Saved

def lookup (cache : Cache) (scope : Nat) (term : Key) (bindings : List Key) : Option Key := do
  let v ← cache (scope,term)
  if v.mode = .uniform ∨ v.bindings = bindings then some v.result else none

def uniformTable (cache : Cache) : Table Key := fun key => do
  let v ← cache key
  if v.mode = .uniform then some v.result else none

def locals (rows : Rows) (bs : List Key) : Option Locals := do
  let ids := rows.map Prod.fst
  let v ← reindex (reader rows) ids
  let hs ← bs.mapM (rank ids)
  readBindings (v.graph []) hs

private theorem ranks_keys {ids bs : List Key} {hs : List (Fin ids.length)}
    (ok : bs.mapM (rank ids) = some hs) : hs.map (fun i => ids[i.val]) = bs := by
  induction bs generalizing hs with
  | nil => cases ok; rfl
  | cons h tail ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨i,selected,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨is,ranked,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [ih ranked,rank_sound selected]

theorem locals_stack {rows : Rows} (ok : locals rows bs = some ctx) :
    Stack (reader rows) bs.reverse ctx := by
  obtain ⟨v,live,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨hs,ranked,decoded⟩ := Option.bind_eq_some_iff.mp next
  have seen := stored_stack live [] hs decoded
  rwa [ranks_keys ranked] at seen

theorem stack_retain {earlier later : Reader} (keep : Reader.Keeps earlier later) (stack : Stack earlier bs ctx) :
    Stack later bs ctx := by
  induction stack with
  | empty => exact .empty
  | extend _ found ih => exact .extend ih (Reader.retain keep found)

theorem stack_unique (x : Stack rd bs ctx) (y : Stack rd bs other) : ctx = other := by
  induction x generalizing other with
  | empty => cases y; rfl
  | extend _ lhs ih =>
    cases y with
    | extend prior rhs =>
      cases ih prior
      have same := unique_read lhs rhs
      have eq := Option.some.inj (((scope_exact _ _ _).mpr rfl).symm.trans
        ((scope_exact _ _ _).mpr same))
      cases eq
      rfl

def Certified (rd : Reader) (sig : Sig) (h : Key) (v : Saved) : Prop :=
  match v.mode with
  | .uniform => Uniform rd sig h v.result
  | .bound => ∃ ctx, Stack rd v.bindings.reverse ctx ∧ PhysicalTyping rd sig ctx h v.result

def WellTyped (rd : Reader) (sig : Sig) (cache : Cache) :=
  ∀ scope h v, cache (scope,h) = some v → Certified rd sig h v

theorem cache_typed {scope : Nat} (valid : WellTyped rd sig cache) (found : lookup cache scope term bindings = some k)
    (stack : Stack rd bindings.reverse ctx) : PhysicalTyping rd sig ctx term k := by
  obtain ⟨v,prior,test⟩ := Option.bind_eq_some_iff.mp found
  have known := valid _ _ _ prior
  split at test <;> try contradiction
  rename_i usable
  cases test
  cases m : v.mode with
  | uniform => exact (by simpa [Certified,m] using known : Uniform rd sig term v.result) ctx
  | bound =>
    obtain ⟨ctx',old,typed⟩ : ∃ c, Stack rd v.bindings.reverse c ∧ PhysicalTyping rd sig c term v.result := by
      simpa [Certified,m] using known
    rw [usable.resolve_left (by simp [m])] at old
    exact stack_unique old stack ▸ typed

theorem uniform_typed (valid : WellTyped rd sig cache) : ReturnSequence.WellTyped rd sig (uniformTable cache) := by
  intro s h k found
  obtain ⟨v,hit,test⟩ := Option.bind_eq_some_iff.mp found
  split at test <;> try contradiction
  rename_i mode
  cases test
  simpa [Certified,mode] using valid s h v hit

private theorem typing_kept {earlier later : Reader} (keep : Reader.Keeps earlier later)
    (typed : PhysicalTyping earlier sig ctx h k) : PhysicalTyping later sig ctx h k := by
  obtain ⟨x,X,a,b,t⟩ := typed
  exact ⟨x,X,Reader.retain keep a,Reader.retain keep b,t⟩

private theorem valid_kept {earlier later : Reader} (keep : Reader.Keeps earlier later)
    (valid : WellTyped earlier sig cache) : WellTyped later sig cache := by
  intro s h v found
  have known := valid s h v found
  cases mode : v.mode with
  | uniform =>
    simp only [Certified,mode] at known ⊢
    exact known.retain keep
  | bound =>
    simp only [Certified,mode] at known ⊢
    obtain ⟨ctx,snap,typed⟩ := known
    exact ⟨ctx,stack_retain keep snap,typing_kept keep typed⟩

abbrev Fresh := Cache → Row → Option Mode

def FreshSound (sig : Sig) (records : List Row) (fresh : Fresh) :=
  ∀ cache r ctx mode, r ∈ records → r.kind = .store → cache (r.scope,r.term) = none →
    WellTyped r.read sig cache → Stack r.read r.bindings.reverse ctx → fresh cache r = some mode →
    match mode with
    | .uniform => Uniform r.read sig r.term r.result
    | .bound => PhysicalTyping r.read sig ctx r.term r.result

private def write (cache : Cache) (r : Row) (m : Mode) : Cache :=
  fun key => if key = (r.scope,r.term) then some ⟨r.bindings,r.result,m⟩ else cache key

private def advance (fresh : Fresh) (cache : Cache) (r : Row) : Option Cache :=
  match r.kind with
  | .hit => if lookup cache r.scope r.term r.bindings = some r.result then some cache else none
  | .store =>
    match cache (r.scope,r.term) with
    | none => (fresh cache r).map (write cache r)
    | some _ => none

private theorem advanced {next : Cache} (sound : FreshSound sig records fresh) (seen : r ∈ records)
    (valid : WellTyped r.read sig cache) (stack : Stack r.read r.bindings.reverse ctx)
    (done : advance fresh cache r = some next) :
    PhysicalTyping r.read sig ctx r.term r.result ∧ WellTyped r.read sig next := by
  cases kind : r.kind with
  | hit =>
    simp only [advance,kind] at done
    split at done <;> try contradiction
    next found => cases done; exact ⟨cache_typed valid found stack,valid⟩
  | store =>
    cases prior : cache (r.scope,r.term) with
    | some v => simp [advance,kind,prior] at done
    | none =>
      cases ran : fresh cache r with
      | none => simp [advance,kind,prior,ran] at done
      | some mode =>
        simp only [advance,kind,prior,ran,Option.map_some,Option.some.injEq] at done
        subst next
        have evidence := sound cache r ctx mode seen kind prior valid stack ran
        have stored : Certified r.read sig r.term ⟨r.bindings,r.result,mode⟩ := by
          cases mode with
          | uniform => exact evidence
          | bound => exact ⟨ctx,stack,evidence⟩
        constructor
        · cases mode with
          | uniform => exact evidence ctx
          | bound => exact evidence
        · intro s h v found
          unfold write at found
          split at found
          · rename_i eq
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
            cases found
            exact stored
          · exact valid s h v found

private def walk (fresh : Fresh) (final before : Rows) (cache : Cache) : List Row → Bool
  | [] => decide (final.take before.length = before)
  | r::rs => if r.rows.take before.length = before ∧ (locals r.rows r.bindings).isSome = true then
      match advance fresh cache r with
      | some next => walk fresh final r.rows next rs
      | none => false
    else false

def check (fresh : Fresh) (final : Rows) (records : List Row) :=
  walk fresh final [] (fun _ => none) records

def TypedReturn (sig : Sig) (final : Rows) (r : Row) : Prop :=
  ∃ ctx, locals r.rows r.bindings = some ctx ∧ Stack r.read r.bindings.reverse ctx ∧
    PhysicalTyping r.read sig ctx r.term r.result ∧ Stack (reader final) r.bindings.reverse ctx ∧
    PhysicalTyping (reader final) sig ctx r.term r.result

private theorem walked (sound : FreshSound sig records fresh) (rest : List Row) {before final : Rows}
    (members : ∀ r ∈ rest, r ∈ records) (valid : WellTyped (reader before) sig cache)
    (done : walk fresh final before cache rest = true) :
    Reader.Keeps (reader before) (reader final) ∧ ∀ r ∈ rest, TypedReturn sig final r := by
  induction rest generalizing before cache with
  | nil => exact ⟨Reader.rows_kept (of_decide_eq_true done),by simp⟩
  | cons r rs ih =>
    simp only [walk] at done
    split at done <;> try contradiction
    rename_i ok
    obtain ⟨ctx,decoded⟩ := Option.isSome_iff_exists.mp ok.2
    have held : Reader.Keeps (reader before) r.read := Reader.rows_kept ok.1
    have stack := locals_stack decoded
    cases call : advance fresh cache r with
    | none => simp [call] at done
    | some next =>
      obtain ⟨typing,well⟩ := advanced sound (members r (.head _)) (valid_kept held valid) stack call
      obtain ⟨later,tail⟩ := ih (fun x hx => members x (.tail r hx)) well (by simpa only [call] using done)
      refine ⟨fun h row prev => later _ _ (held h row prev),?_⟩
      intro x seen
      rcases List.mem_cons.mp seen with rfl | seen
      · exact ⟨ctx,decoded,stack,typing,stack_retain later stack,typing_kept later typing⟩
      · exact tail _ seen

theorem check_sound (sound : FreshSound sig records fresh) (done : check fresh final records = true)
    (r : Row) (seen : r ∈ records) : TypedReturn sig final r :=
  (walked sound records (fun _ h => h) (by intro _ _ _ impossible; cases impossible) done).2 r seen

theorem return_at_final (sound : FreshSound sig records fresh) (eventsMatch : entries events = some (records.map Row.toEntry))
    (done : check fresh final records = true) (returned : (bs,h,k) ∈ DirectLambdaReturn.returns events)
    (bindings : Stack (reader final) bs.reverse ctx) : PhysicalTyping (reader final) sig ctx h k := by
  rw [← entries_calls eventsMatch,List.map_map] at returned
  obtain ⟨r,member,call⟩ := List.mem_map.mp returned
  obtain ⟨rfl,rfl,rfl⟩ : r.bindings = bs ∧ r.term = h ∧ r.result = k := by simpa [Entry.call] using call
  obtain ⟨_,_,_,_,actual,typed⟩ := check_sound sound done r member
  exact stack_unique actual bindings ▸ typed

-- Each occupied key has an earlier writer. Its certification is retained at
-- that writer's heap as well as in the evolving table's typing invariant.
private def Sources (sig : Sig) (past : List Row) (cache : Cache) :=
  ∀ s h v, cache (s,h) = some v → ∃ w ∈ past, w.kind = .store ∧ w.scope = s ∧ w.term = h ∧
    w.result = v.result ∧ w.bindings = v.bindings ∧ Certified w.read sig h v

private theorem sources_next {rows : List Row} (past : Sources sig rows cache) (call : advance fresh cache r = some after)
    (typed : WellTyped r.read sig after) : Sources sig (rows ++ [r]) after := by
  intro s h v found
  have previous (old : cache (s,h) = some v) :
      ∃ w ∈ rows ++ [r], w.kind = .store ∧ w.scope = s ∧ w.term = h ∧
        w.result = v.result ∧ w.bindings = v.bindings ∧ Certified w.read sig h v := by
    obtain ⟨w,mem,rest⟩ := past s h v old
    exact ⟨w,List.mem_append_left [r] mem,rest⟩
  cases kind : r.kind with
  | hit =>
    simp only [advance,kind] at call
    split at call <;> try contradiction
    cases call
    exact previous found
  | store =>
    cases empty : cache (r.scope,r.term) with
    | some => simp [advance,kind,empty] at call
    | none =>
      obtain ⟨mode,built,equal⟩ := Option.map_eq_some_iff.mp
        (show (fresh cache r).map (write cache r) = some after by simpa [advance,kind,empty] using call)
      subst after
      have known := typed s h v found
      unfold write at found
      split at found
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        cases found
        exact ⟨r,by simp,kind,rfl,rfl,rfl,rfl,known⟩
      · exact previous found

private def WriterFor (sig : Sig) (hit w : Row) :=
  w.kind = .store ∧ w.scope = hit.scope ∧ w.term = hit.term ∧ w.result = hit.result ∧
    (w.bindings = hit.bindings ∨ Uniform w.read sig hit.term hit.result)

private theorem hit_prefix (sound : FreshSound sig records fresh) (pre : List Row) {past rest : List Row}
    {hit : Row} {before : Rows} {cache : Cache}
    (members : ∀ r ∈ pre ++ hit :: rest, r ∈ records) (sources : Sources sig past cache)
    (valid : WellTyped (reader before) sig cache)
    (done : walk fresh final before cache (pre ++ hit::rest) = true) (kind : hit.kind = .hit) :
    ∃ w ∈ past ++ pre, WriterFor sig hit w := by
  induction pre generalizing before cache past with
  | nil =>
    simp only [List.nil_append,walk] at done
    split at done <;> try contradiction
    cases a : advance fresh cache hit with
    | none => simp [a] at done
    | some next =>
      simp only [advance,kind] at a
      split at a <;> try contradiction
      rename_i usable
      obtain ⟨v,written,access⟩ := Option.bind_eq_some_iff.mp usable
      split at access <;> try contradiction
      rename_i permitted
      have correct : v.result = hit.result := Option.some.inj access
      obtain ⟨w,old,store,scope,term,out,bindings,evidence⟩ := sources hit.scope hit.term v written
      refine ⟨w,by simpa using old,store,scope,term,out.trans correct,?_⟩
      rcases permitted with closed | same
      · right
        simpa [Certified,closed,correct] using evidence
      · exact Or.inl (bindings.trans same)
  | cons r rs ih =>
    simp only [List.cons_append,walk] at done
    split at done <;> try contradiction
    rename_i ok
    cases a : advance fresh cache r with
    | none => simp [a] at done
    | some next =>
      obtain ⟨ctx,decoded⟩ := Option.isSome_iff_exists.mp ok.2
      obtain ⟨_,now⟩ := advanced sound (members r (.head _)) (valid_kept (Reader.rows_kept ok.1) valid)
        (locals_stack decoded) a
      obtain ⟨w,old,facts⟩ := ih (fun w mem => members w (.tail _ mem)) (sources_next sources a now) now
        (by simpa only [a] using done)
      exact ⟨w,by simpa [List.append_assoc] using old,facts⟩

theorem hit_origin (sound : FreshSound sig (previous ++ hit::laterRows) fresh)
    (done : check fresh final (previous ++ hit::laterRows) = true) (kind : hit.kind = .hit) :
    ∃ w ∈ previous, w.kind = .store ∧ w.scope = hit.scope ∧ w.term = hit.term ∧ w.result = hit.result ∧
      (w.bindings = hit.bindings ∨ Uniform w.read sig hit.term hit.result) := by
  have origin := hit_prefix (past:=[]) sound previous (fun _ mem => mem)
    (by intro _ _ _ empty; cases empty) (by intro _ _ _ empty; cases empty) done kind
  simpa [WriterFor] using origin

namespace Example
private def u : Key := ⟨2,1⟩
private def higher : Key := ⟨3,1⟩
private def x : Key := ⟨4,1⟩
private def other : Key := ⟨9,1⟩
private def baseRows : Rows := [(u,.sort 0),(higher,.sort 1),(x,.variable 0)]
private def endRows : Rows := baseRows ++ [(other,.sort 0)]
private def openWriter : Row := ⟨⟨.store,[u],0,x,u⟩,baseRows,[]⟩
private def repeated : Row := ⟨⟨.hit,[u],0,x,u⟩,endRows,[]⟩
private def literal : Row := ⟨⟨.store,[u],0,u,higher⟩,endRows,[]⟩
private def sibling : Row := ⟨⟨.hit,[other],0,u,higher⟩,endRows,[]⟩
private def classify (_ : Cache) (r : Row) : Option Mode := if r.term = x then some .bound else some .uniform

-- Both scopes are zero, and both annotations read back as the same universe.
-- A context-dependent store still requires the original physical binder key.
theorem base_scope :
    check classify endRows [openWriter,repeated,literal,sibling] = true ∧
    check classify endRows [openWriter,{repeated with bindings := [other]}] = false ∧
    check classify endRows [openWriter,{repeated with bindings := []}] = false ∧
    check classify endRows [openWriter,{repeated with scope := 1}] = false ∧
    check classify endRows [literal,{sibling with result := u}] = false ∧
    check classify endRows [literal,{sibling with bindings := [⟨other.slot,2⟩]}] = false := by decide

theorem same_and_other (sig : Sig) :
    TypedReturn sig endRows repeated ∧ TypedReturn sig endRows sibling := by
  have sound : FreshSound sig [openWriter,repeated,literal,sibling] classify := by
    intro cache r ctx mode seen store _ _ stack accepted
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · change some Mode.bound = some mode at accepted
      cases accepted
      have actual : Stack openWriter.read [u] ⟨1,.ext .empty (.univ 0)⟩ := .extend .empty (.univ rfl)
      obtain rfl := stack_unique stack actual
      exact ⟨.var 0,.univ 0,.var rfl,.univ rfl,.var 0⟩
    · contradiction
    · change some Mode.uniform = some mode at accepted
      cases accepted
      intro atCtx
      exact ⟨.univ 0,.univ 1,.univ rfl,.univ rfl,.sort⟩
    · contradiction
  exact ⟨check_sound sound base_scope.1 repeated (by simp),check_sound sound base_scope.1 sibling (by simp)⟩
end Example

#print axioms Example.base_scope
#print axioms Example.same_and_other
#print axioms locals_stack
#print axioms stack_unique
#print axioms cache_typed
#print axioms uniform_typed
#print axioms check_sound
#print axioms return_at_final
#print axioms hit_origin
end Omega.Strengthening.Runtime.ContextReturns
