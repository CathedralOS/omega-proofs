import FunctionEtaKeys
import ClosureCore

namespace Omega.FormationTyping.AuthorizedDeclarations
open Omega.Dependent Omega.KeyFraming Omega.KeyTable
open FunctionEtaCertificate

-- Types and local proof bodies belong to the dependent function calculus. An
-- ordinary definition may also cite an earlier declaration by its exact ordinal.
inductive Witness where
  | localTerm (t : Tm 0)
  | reference (index : Nat)

structure Row where
  type : Tm 0
  body : Option Witness

structure Limits where
  comparison : Comparison
  limit : Nat
  steps : Nat
  depth : Nat
  rounds : Nat

abbrev localCheck (cfg : Limits) (fuel : Nat) (t T : Tm 0) :=
  checkClosedWith cfg.comparison cfg.limit cfg.steps cfg.depth cfg.rounds fuel t T

def sortOf (cfg : Limits) (T : Tm 0) (fuel : Nat) : SortResult :=
  asSort (Ordinary.engine 0 (ConversionDecision.decision cfg.steps) cfg.depth .empty T fuel)

theorem sortOf_sound (found : sortOf cfg T fuel = some (k,l,rest)) :
    Declarative.Derives 0 .empty T (.univ k l) :=
  (sort_correct (ConversionDecision.ordinary_engine_sound cfg.steps 0 cfg.depth _ _ _ .empty) found).1

-- A successful observation names the actual algorithm result for this witness.
-- Constant checking compares the type from its prefix row with the caller's type.
inductive Observed (cfg : Limits) (rows : List Row) (bound : Nat) : Witness → Tm 0 → Prop where
  | localTerm : localCheck cfg fuel t T = some rest → Observed cfg rows bound (.localTerm t) T
  | reference (earlier : i < bound) (row : rows[i]? = some d)
      (formed : sortOf cfg T fuel = some (k,l,left))
      (compared : (compareTypes cfg.comparison 0 cfg.limit cfg.steps cfg.depth cfg.rounds
        .empty .empty d.type T k l (sortOf_sound formed) left).isSome) :
      Observed cfg rows bound (.reference i) T

def FormedRows (cfg : Limits) (rows : List Row) : Prop :=
  ∀ i d, rows[i]? = some d →
    (∃ fuel k l rest, sortOf cfg d.type fuel = some (k,l,rest)) ∧
    ∀ b, d.body = some b → Observed cfg rows i b d.type

def roots (rows : List Row) : Witness → List (Fin rows.length)
  | .localTerm _ => []
  | .reference i => if h : i < rows.length then [⟨i,h⟩] else []

def edges (rows : List Row) (i : Fin rows.length) : List (Fin rows.length) :=
  match rows[i].body with
  | none => []
  | some b => roots rows b

def opaqueAt (rows : List Row) (i : Fin rows.length) : Bool := rows[i].body.isNone

def approved (rows : List Row) (w : Witness) (grants : List Nat) : Bool :=
  (Omega.Closure.assumptions (edges rows) (roots rows w) (opaqueAt rows)).all (fun i => grants.contains i.val)

-- An ordinal can enter the derivation as a premise only if that exact
-- declaration is opaque and authorized. A definition supplies a derivation of its body.
inductive Derives (rows : List Row) (grants : List Nat) : Witness → Tm 0 → Prop where
  | localTerm : Contextual.Has 0 .empty t T → Derives rows grants (.localTerm t) T
  | premise (row : rows[i]? = some d) (opaqueBody : d.body = none)
      (formed : Declarative.Sorted 0 .empty d.type) (permitted : i ∈ grants) :
      Derives rows grants (.reference i) d.type
  | definition (row : rows[i]? = some d) (value : d.body = some b) (proved : Derives rows grants b d.type) :
      Derives rows grants (.reference i) d.type
  | convert : Derives rows grants w A → Contextual.Same 0 .empty A T (.univ k l) →
      Declarative.Derives 0 .empty T (.univ k l) → Derives rows grants w T

theorem observed_derives (formed : FormedRows cfg rows)
    (seen : Observed cfg rows rows.length witness requested)
    (permitted : approved rows witness grants = true) : Derives rows grants witness requested := by
  let Reached := Omega.Closure.Reach (edges rows) (roots rows witness)
  have useGrant (i : Fin rows.length) (mem : Reached i) (op : opaqueAt rows i = true) : i.val ∈ grants := by
    have use := (Omega.Closure.assumption_iff (edges rows) (roots rows witness) (opaqueAt rows) i).mpr ⟨mem,op⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp permitted i use)
  have build (n : Nat) (b : Witness) (T : Tm 0) (run : Observed cfg rows n b T)
      (covered : ∀ i ∈ roots rows b, Reached i) : Derives rows grants b T := by
    induction n using Nat.strongRecOn generalizing b T with
    | ind n ih =>
      cases run with
      | localTerm hit => exact .localTerm (check_closed_sound hit).1
      | @reference i d _ _ k l _ before hit typ checked =>
        obtain ⟨valid,value⟩ := List.getElem?_eq_some_iff.mp hit
        let j : Fin rows.length := ⟨i,valid⟩
        have reach : Reached j := covered j (by simp [roots,valid,j])
        have typed : Derives rows grants (.reference i) d.type := by
          obtain ⟨⟨_,kind,level,_,sort⟩,body⟩ := formed _ _ hit
          cases eq : d.body with
          | none =>
            exact .premise hit eq ⟨kind,level,sortOf_sound sort⟩ (useGrant j reach (by simp [opaqueAt,j,value,eq]))
          | some b =>
            apply Derives.definition hit eq
            exact ih i before b d.type (body b eq) (fun x hx => .step reach (by simpa [edges,j,value,eq] using hx))
        obtain ⟨answer,_⟩ := Option.isSome_iff_exists.mp checked
        exact .convert typed answer.property (sortOf_sound typ)
  exact build rows.length witness requested seen (fun _ hi => .root hi)

-- These two routines carry the remaining reduction budget through declaration
-- formation and the final witness, so accepted runs supply every observation.
def observe (cfg : Limits) (rows : List Row) (bound : Nat) (w : Witness) (T : Tm 0)
    (fuel : Nat) : Option { _rest : Nat // Observed cfg rows bound w T } :=
  match w with
  | .localTerm t =>
    match checked : localCheck cfg fuel t T with
    | none => none
    | some left => some ⟨left,.localTerm checked⟩
  | .reference i =>
    if earlier : i < bound then
      match row : rows[i]?, formed : sortOf cfg T fuel with
      | some d,some (k,l,left) =>
        match checked : compareTypes cfg.comparison 0 cfg.limit cfg.steps cfg.depth cfg.rounds
            .empty .empty d.type T k l (sortOf_sound formed) left with
        | some answer => some ⟨answer.val,.reference earlier row formed (by simp [checked])⟩
        | none => none
      | _,_ => none
    else none

def ValidRow (cfg : Limits) (rows : List Row) (i : Nat) (d : Row) : Prop :=
  (∃ fuel k l rest, sortOf cfg d.type fuel = some (k,l,rest)) ∧
  ∀ b, d.body = some b → Observed cfg rows i b d.type

def formRow (cfg : Limits) (rows : List Row) (i : Nat) (d : Row) (fuel : Nat) :
    Option { _rest : Nat // ValidRow cfg rows i d } :=
  match sorted : sortOf cfg d.type fuel with
  | none => none
  | some (k,l,left) =>
    match body : d.body with
    | none => some ⟨left,⟨fuel,k,l,left,sorted⟩,fun _ h => by simp [body] at h⟩
    | some b => do
      let result ← observe cfg rows i b d.type left
      return ⟨result.val,⟨fuel,k,l,left,sorted⟩,fun v h => by
        obtain rfl := Option.some.inj (body.symm.trans h)
        exact result.property⟩

def formPrefix (cfg : Limits) (rows : List Row) (fuel : Nat) : (n : Nat) →
    Option { _rest : Nat // ∀ i < n, ∀ d, rows[i]? = some d → ValidRow cfg rows i d }
  | 0 => some ⟨fuel,fun _ h => by omega⟩
  | n+1 => do
    let prefixResult ← formPrefix cfg rows fuel n
    match found : rows[n]? with
    | none => none
    | some row =>
      let result ← formRow cfg rows n row prefixResult.val
      return ⟨result.val,fun i earlier d hit => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ earlier) with prior|rfl
        · exact prefixResult.property i prior d hit
        · obtain rfl := Option.some.inj (found.symm.trans hit)
          exact result.property⟩

def check (cfg : Limits) (rows : List Row) (w : Witness) (T : Tm 0) (grants : List Nat) (fuel : Nat) :
    Option Nat := do
  let prefixResult ← formPrefix cfg rows fuel rows.length
  let result ← observe cfg rows rows.length w T prefixResult.val
  if approved rows w grants then some result.val else none

theorem check_sound (ok : check cfg rows w T grants fuel = some left) : Derives rows grants w T := by
  cases sig : formPrefix cfg rows fuel rows.length with
  | none => simp [check,sig] at ok
  | some p =>
    cases result : observe cfg rows rows.length w T p.val with
    | none => simp [check,sig,result] at ok
    | some done =>
      have permitted : approved rows w grants = true := by
        cases allow : approved rows w grants <;> simp_all [check]
      exact observed_derives (fun i d h => p.property i (List.getElem?_eq_some_iff.mp h).choose d h)
        done.property permitted

-- Interpreting an opaque grant supplies an inhabitant only for that ordinal.
-- All local and transparent proof bodies obtain their typing from recorded checks.
inductive Denotes (rows : List Row) (grantValue : Nat → Tm 0) : Witness → Tm 0 → Prop where
  | localTerm : Denotes rows grantValue (.localTerm t) t
  | opaqueRow : rows[i]? = some d → d.body = none → Denotes rows grantValue (.reference i) (grantValue i)
  | definition : rows[i]? = some d → d.body = some b → Denotes rows grantValue b t →
      Denotes rows grantValue (.reference i) t

theorem Derives.interpret (proof : Derives rows grants w T) (values : Nat → Tm 0)
    (realize : ∀ i d, i ∈ grants → rows[i]? = some d → d.body = none → Contextual.Has 0 .empty (values i) d.type) :
    ∃ t, Denotes rows values w t ∧ Contextual.Has 0 .empty t T := by
  induction proof with
  | localTerm typed => exact ⟨_,.localTerm,typed⟩
  | premise row op _ granted => exact ⟨_,.opaqueRow row op,realize _ _ granted row op⟩
  | definition row body _ ih =>
    obtain ⟨v,den,typed⟩ := ih
    exact ⟨v,.definition row body den,typed⟩
  | convert _ eq target ih =>
    obtain ⟨v,den,typed⟩ := ih
    exact ⟨v,den,.convert typed eq target⟩

def witnessTree : Witness → Tree CertificateKeys.Payload
  | .localTerm t => CertificateKeys.tree t
  | .reference i => .node (20,.constant i []) []

def rowTree (r : Row) : Decl (Tree CertificateKeys.Payload) :=
  (0,CertificateKeys.tree r.type,r.body.map witnessTree,.ordinary)

def statement (rows : List Row) (w : Witness) (T : Tm 0) : Statement (Tree CertificateKeys.Payload) :=
  (0,rows.map rowTree,[],witnessTree w,CertificateKeys.tree T)

private theorem unlikeConstant (t : Tm n) (i : Nat) : CertificateKeys.tree t ≠ .node (20,.constant i []) [] := by
  cases t <;> simp [CertificateKeys.tree]

private theorem witness_injective {v w : Witness} (same : witnessTree v = witnessTree w) : v = w := by
  cases v with
  | localTerm t =>
    cases w with
    | localTerm r => exact congrArg Witness.localTerm (CertificateKeys.tree_injective _ _ same)
    | reference i => exact False.elim (unlikeConstant t i same)
  | reference i =>
    cases w with
    | localTerm t => exact False.elim (unlikeConstant t i same.symm)
    | reference j => simpa [witnessTree] using same

private theorem rows_injective (xs ys : List Row) (same : xs.map rowTree = ys.map rowTree) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at same
      have ht := CertificateKeys.tree_injective _ _ (congrArg (fun (r : Decl _) => r.2.1) same.1)
      have hb := congrArg (fun (r : Decl _) => r.2.2.1) same.1
      have bodies : x.body = y.body := by
        cases a : x.body <;> cases b : y.body <;> simp [rowTree,a,b] at hb ⊢
        exact witness_injective hb
      have eq : x = y := by cases x; cases y; simp_all
      rw [eq,ih _ same.2]

-- Equality of independently written keys binds both the full declaration
-- roster and the request. The witness remains the one read from the packet.
theorem exact_requested {codec : RowCodec CertificateKeys.Payload Bytes} (pr : Prefix codec)
    (arena : Arena CertificateKeys.Payload A K) (start : A)
    (incoming caller : Encoding CertificateKeys.Payload)
    (receivedRows requestedRows : List Row) (witness : Witness) (attached requested : Tm 0)
    (incomingMeaning : incoming.statement = some (Omega.KeyBinding.carrier (statement receivedRows witness attached)))
    (callerMeaning : caller.statement = some (Omega.KeyBinding.carrier (statement requestedRows (.localTerm requested) requested)))
    (incomingOrder : Ordered codec incoming.rows) (callerOrder : Ordered codec caller.rows)
    (incomingRoom : incoming.rows.length ≤ arena.room start) (callerRoom : caller.rows.length ≤ arena.room start)
    (matched : incoming.bytes = caller.bytes)
    (accepted : check cfg receivedRows witness attached grants fuel = some left) :
    receivedRows = requestedRows ∧ attached = requested ∧ Derives requestedRows grants witness requested := by
  have read := (Omega.KeyBinding.read_after_write pr arena start incoming incomingOrder incomingRoom).trans incomingMeaning
  rw [matched,Omega.KeyBinding.read_after_write pr arena start caller callerOrder callerRoom,callerMeaning] at read
  have same := (Option.some.inj read).symm
  have sig := rows_injective _ _ (congrArg (fun (s : Statement _) => s.2.1) same)
  have goal := CertificateKeys.tree_injective _ _ (congrArg (fun (s : Statement _) => s.2.2.2.2) same)
  exact ⟨sig,goal,sig ▸ goal ▸ check_sound accepted⟩

private def readWitness (limit : Nat) (raw : Tree CertificateKeys.Payload) :
    Option { w : Witness // witnessTree w = raw } :=
  match raw with
  | .node (20,.constant i []) [] => some ⟨.reference i,rfl⟩
  | other => (CertificateKeys.readTerm limit 0 other).map (fun t => ⟨.localTerm t.val,t.property⟩)

private def readRow (limit : Nat) : (raw : Decl (Tree CertificateKeys.Payload)) →
    Option { row : Row // rowTree row = raw }
  | (arity,ty,body,.ordinary) => do
    if zero : arity = 0 then
      let T ← CertificateKeys.readTerm limit 0 ty
      match value : body with
      | none => return ⟨⟨T.val,none⟩,by simp [rowTree,T.property,zero,value]⟩
      | some raw =>
        let b ← readWitness limit raw
        return ⟨⟨T.val,some b.val⟩,by simp [rowTree,T.property,b.property,zero,value]⟩
    else none
  | _ => none

private def readRows (limit : Nat) : (raw : List (Decl (Tree CertificateKeys.Payload))) →
    Option { rows : List Row // rows.map rowTree = raw }
  | [] => some ⟨[],rfl⟩
  | d :: ds => do
    let r ← readRow limit d
    let rs ← readRows limit ds
    return ⟨r.val :: rs.val,by simp [r.property,rs.property]⟩

structure Packet where
  rows : List Row
  witness : Witness
  expected : Tm 0

def readPacket (limit : Nat) : (raw : Statement (Tree CertificateKeys.Payload)) →
    Option { p : Packet // statement p.rows p.witness p.expected = raw }
  | (arity,ds,context,w,T) => do
    if valid : arity = 0 ∧ context = [] then
      let rows ← readRows limit ds
      let witness ← readWitness limit w
      let expected ← CertificateKeys.readTerm limit 0 T
      return ⟨⟨rows.val,witness.val,expected.val⟩,by
        simp [statement,rows.property,witness.property,expected.property,valid.1,valid.2]⟩
    else none

def receive {codec : RowCodec CertificateKeys.Payload Bytes} (pr : Prefix codec)
    (arena : Arena CertificateKeys.Payload A K) (start : A)
    (payload incoming caller : Bytes) (cfg : Limits) (grants : List Nat) (readLimit fuel : Nat) : Option Nat := do
  if incoming ≠ caller then none else
    let raw ← Omega.KeyBinding.structuralRead pr arena start payload
    let p ← readPacket readLimit raw
    check cfg p.val.rows p.val.witness p.val.expected grants fuel

theorem packet_sound {codec : RowCodec CertificateKeys.Payload Bytes} (pr : Prefix codec)
    (arena : Arena CertificateKeys.Payload A K) (start : A)
    (payload incoming caller : Encoding CertificateKeys.Payload)
    (receivedRows requestedRows : List Row) (witness : Witness) (attached requested : Tm 0)
    (payloadMeaning : payload.statement = some (statement receivedRows witness attached))
    (incomingMeaning : incoming.statement = some (Omega.KeyBinding.carrier (statement receivedRows witness attached)))
    (callerMeaning : caller.statement = some (Omega.KeyBinding.carrier (statement requestedRows (.localTerm requested) requested)))
    (payloadOrder : Ordered codec payload.rows) (incomingOrder : Ordered codec incoming.rows)
    (callerOrder : Ordered codec caller.rows) (payloadRoom : payload.rows.length ≤ arena.room start)
    (incomingRoom : incoming.rows.length ≤ arena.room start) (callerRoom : caller.rows.length ≤ arena.room start)
    (accepted : receive pr arena start payload.bytes incoming.bytes caller.bytes cfg grants readLimit fuel = some left) :
    receivedRows = requestedRows ∧ attached = requested ∧ Derives requestedRows grants witness requested := by
  by_cases matched : incoming.bytes = caller.bytes
  case neg => simp [receive,matched] at accepted
  have raw := (Omega.KeyBinding.read_after_write pr arena start payload payloadOrder payloadRoom).trans payloadMeaning
  cases parsed : readPacket readLimit (statement receivedRows witness attached) with
  | none => simp [receive,matched,raw,parsed] at accepted
  | some p =>
    have h := p.property
    have sig := rows_injective _ _ (congrArg (fun (s : Statement _) => s.2.1) h)
    have proved := witness_injective (congrArg (fun (s : Statement _) => s.2.2.2.1) h)
    have goal := CertificateKeys.tree_injective _ _ (congrArg (fun (s : Statement _) => s.2.2.2.2) h)
    apply exact_requested pr arena start incoming caller receivedRows requestedRows witness attached requested
      incomingMeaning callerMeaning incomingOrder callerOrder incomingRoom callerRoom matched
    simpa [receive,matched,raw,parsed,sig,proved,goal] using accepted

namespace Example
private abbrev U (n : Nat) : Tm 0 := .univ .relevant (.lit n)
private def limits : Limits := ⟨.projected,4,6,6,5⟩
private def rows : List Row :=
  [⟨U 1,none⟩,⟨U 1,none⟩,⟨U 1,some (.reference 0)⟩,
   ⟨U 1,some (.reference 2)⟩,⟨U 1,some (.localTerm (U 0))⟩]

-- The two definitions at ordinals 2 and 3 lead to opaque premise 0. The
-- local body at 4 proves the same type without any grant.
#guard check limits rows (.reference 3) (U 1) [0] 8 == some 8
#guard check limits rows (.reference 3) (U 1) [1,2,3] 8 == none
#guard check limits rows (.reference 4) (U 1) [] 8 == some 8
#guard check limits rows (.reference 3) (U 0) [0] 8 == none
#guard (readWitness 4 (.node (20,.constant 0 [.lit 0]) [])).isNone

-- A prefix cannot use a later declaration, even when the final witness
-- has its own valid local proof. All declaration bodies are checked.
theorem invalid_prefix :
    check limits [⟨U 1,some (.reference 1)⟩,⟨U 1,none⟩] (.localTerm (U 0)) (U 1) [] 8 = none ∧
    check limits [⟨U 0,some (.localTerm (U 0))⟩] (.localTerm (U 0)) (U 1) [] 8 = none := by decide

end Example

#print axioms Example.invalid_prefix
#print axioms check_sound
#print axioms Derives.interpret
#print axioms packet_sound

#print axioms observed_derives
#print axioms exact_requested
end Omega.FormationTyping.AuthorizedDeclarations
