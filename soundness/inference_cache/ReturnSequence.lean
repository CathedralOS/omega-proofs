import DirectLambdaReturn
import RecordedInsert

namespace Omega.Strengthening.Runtime.ReturnSequence
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

abbrev Rows := List (Key × TermRow Key)
def reader (rows : Rows) : Reader := fun h => rows.lookup h

inductive Kind | store | hit deriving DecidableEq, Repr

structure Entry where
  kind : Kind
  bindings : List Key
  scope : Nat
  term : Key
  result : Key
  deriving DecidableEq

def Entry.call (r : Entry) := (r.bindings,r.term,r.result)

structure Row extends Entry where
  rows : Rows
  children : List (Nat × Key × Key)

def Row.read (r : Row) := reader r.rows

-- A hit reports its current binder vector. A store uses the vector saved
-- at its request. The effective cache scope comes from the scheduler's key.
def entries : List (CallTrace.Event Key (List Key) Key) → Option (List Entry)
  | [] => some []
  | .miss _ _ :: es => entries es
  | .hit bs q k :: es =>
    if bs = q.context then (entries es).map (⟨.hit,bs,q.key.1,q.term,k⟩ :: ·) else none
  | .store q k :: es => (entries es).map (⟨.store,q.context,q.key.1,q.term,k⟩ :: ·)

theorem entries_calls {es : List (CallTrace.Event Key (List Key) Key)}
    (logged : entries es = some xs) : xs.map Entry.call = DirectLambdaReturn.returns es := by
  induction es generalizing xs with
  | nil => cases logged; rfl
  | cons e es ih =>
    cases e with
    | miss => exact ih logged
    | hit bs q k =>
      by_cases eq : bs = q.context
      · subst bs
        simp only [entries] at logged
        obtain ⟨rs,tail,rfl⟩ := Option.map_eq_some_iff.mp logged
        simpa [Entry.call,DirectLambdaReturn.returns] using congrArg (List.cons (q.context,q.term,k)) (ih tail)
      · simp [entries,eq] at logged
    | store q k =>
      obtain ⟨rs,tail,rfl⟩ := Option.map_eq_some_iff.mp logged
      simpa [Entry.call,DirectLambdaReturn.returns] using congrArg (List.cons (q.context,q.term,k)) (ih tail)

def Uniform (rd : Reader) (sig : Sig) (h k : Key) :=
  ∀ ctx : Locals, PhysicalTyping rd sig ctx h k

def WellTyped (rd : Reader) (sig : Sig) (t : Table Key) :=
  ∀ (scope : Nat) (h k : Key), t (scope,h) = some k → Uniform rd sig h k

def FreshSound (sig : Sig) (records : List Row) (fresh : Table Key → Row → Bool) :=
  ∀ t r, r ∈ records → r.kind = .store → t (r.scope,r.term) = none → WellTyped r.read sig t →
    fresh t r = true → Uniform r.read sig r.term r.result

theorem Uniform.retain {before after : Reader} (keep : Reader.Keeps before after) (typed : Uniform before sig h k) :
    Uniform after sig h k := by
  intro ctx
  obtain ⟨x,X,subject,result,typing⟩ := typed ctx
  exact ⟨x,X,Reader.retain keep subject,Reader.retain keep result,typing⟩

private def advance (fresh : Table Key → Row → Bool) (t : Table Key) (r : Row) : Option (Table Key) :=
  match r.kind with
  | .hit => if t (r.scope,r.term) = some r.result then some t else none
  | .store =>
    if t (r.scope,r.term) = none ∧ fresh t r = true then some (put t (r.scope,r.term) r.result) else none

private theorem advanced (sound : FreshSound sig records fresh) {t next : Table Key} {r : Row} (seen : r ∈ records)
    (prior : WellTyped r.read sig t) (done : advance fresh t r = some next) :
    Uniform r.read sig r.term r.result ∧ WellTyped r.read sig next := by
  cases kind : r.kind with
  | hit =>
    simp only [advance,kind] at done
    split at done <;> try contradiction
    next found => cases done; exact ⟨prior _ _ _ found,prior⟩
  | store =>
    simp only [advance,kind] at done
    split at done <;> try contradiction
    next ok =>
      cases done
      have typed := sound t r seen kind ok.1 prior ok.2
      refine ⟨typed,?_⟩
      intro scope h k found
      unfold put at found
      split at found
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        cases found
        exact typed
      · exact prior _ _ _ found

private def walk (fresh : Table Key → Row → Bool) (final : Rows) (before : Rows) (table : Table Key) :
    List Row → Bool
  | [] => decide (final.take before.length = before)
  | r::rs => if r.rows.take before.length = before then
      match advance fresh table r with
      | some next => walk fresh final r.rows next rs
      | none => false
    else false

def check (fresh : Table Key → Row → Bool) (final : Rows) (records : List Row) :=
  walk fresh final [] (fun _ => none) records

private theorem walked (sound : FreshSound sig records fresh) (rest : List Row) {before final : Rows} {table : Table Key}
    (members : ∀ r ∈ rest, r ∈ records) (valid : WellTyped (reader before) sig table)
    (done : walk fresh final before table rest = true) :
    Reader.Keeps (reader before) (reader final) ∧ ∀ r ∈ rest,
      Uniform r.read sig r.term r.result ∧ Uniform (reader final) sig r.term r.result := by
  induction rest generalizing before table with
  | nil =>
    exact ⟨Reader.rows_kept (of_decide_eq_true done),by simp⟩
  | cons r rs ih =>
    simp only [walk] at done
    split at done <;> try contradiction
    rename_i extendsRows
    cases call : advance fresh table r with
    | none => simp [call] at done
    | some next =>
      have kept : Reader.Keeps (reader before) r.read := Reader.rows_kept extendsRows
      have here : WellTyped r.read sig table := fun s h k hit => (valid s h k hit).retain kept
      obtain ⟨typed,now⟩ := advanced sound (members r (.head _)) here call
      obtain ⟨later,tail⟩ := ih (fun x hx => members x (.tail r hx)) now (by simpa only [call] using done)
      refine ⟨fun h row found => later h row (kept h row found),?_⟩
      intro row mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨typed,typed.retain later⟩
      · exact tail _ rest

theorem check_sound {records : List Row} (sound : FreshSound sig records fresh) {final : Rows}
    (done : check fresh final records = true) (r : Row) (seen : r ∈ records) :
    Uniform r.read sig r.term r.result ∧ Uniform (reader final) sig r.term r.result :=
  (walked sound records (fun _ h => h) (by intro _ _ _ impossible; contradiction) done).2 r seen

theorem return_at_final {records : List Row} (sound : FreshSound sig records fresh)
    (logged : entries events = some (records.map Row.toEntry)) (done : check fresh final records = true)
    (seen : (bs,h,k) ∈ DirectLambdaReturn.returns events) : Uniform (reader final) sig h k := by
  rw [← entries_calls logged,List.map_map] at seen
  obtain ⟨r,member,call⟩ := List.mem_map.mp seen
  have typed := (check_sound sound done r member).2
  obtain ⟨_,rfl,rfl⟩ : r.bindings = bs ∧ r.term = h ∧ r.result = k := by simpa [Entry.call] using call
  exact typed

namespace Example
private def subject : Key := ⟨2,3⟩
private def returned : Key := ⟨5,1⟩
private def cells : Rows := [(subject,.sort 0),(returned,.sort 1)]
private def extra : Key := ⟨7,2⟩
private def final : Rows := cells ++ [(extra,.variable 0)]
private def saved : Row := ⟨⟨.store,[subject],2,subject,returned⟩,cells,[]⟩
private def hit : Row := ⟨⟨.hit,[subject],2,subject,returned⟩,final,[]⟩
private def sorts (_ : Table Key) (r : Row) : Bool :=
  decide (r.read r.term = some (.sort 0) ∧ r.read r.result = some (.sort 1))

-- The earlier universe result remains well typed after the extra allocation.
-- Scope, generation, return value and earlier snapshot contents are all checked.
theorem structural_controls :
    check sorts final [saved,hit] = true ∧
    check sorts final [hit,saved] = false ∧
    check sorts final [saved,saved] = false ∧
    check sorts final [saved,{hit with scope := 0}] = false ∧
    check sorts final [saved,{hit with term := ⟨subject.slot,subject.generation+1⟩}] = false ∧
    check sorts final [saved,{hit with result := extra}] = false ∧
    check sorts final [saved,{hit with rows := [(subject,.sort 1),(returned,.sort 1)]}] = false ∧
    check sorts cells [saved,hit] = false := by decide

theorem hit_typed (sig : Sig) : Uniform hit.read sig subject returned := by
  have sound : FreshSound sig [saved,hit] sorts := by
    intro _ r _ _ _ _ ok ctx
    obtain ⟨lhs,rhs⟩ := of_decide_eq_true ok
    exact ⟨.univ 0,.univ 1,.univ lhs,.univ rhs,.sort⟩
  exact (check_sound sound structural_controls.1 hit (by simp)).1
end Example

#print axioms Example.structural_controls
#print axioms Example.hit_typed
#print axioms entries_calls
#print axioms check_sound
#print axioms return_at_final
end Omega.Strengthening.Runtime.ReturnSequence
