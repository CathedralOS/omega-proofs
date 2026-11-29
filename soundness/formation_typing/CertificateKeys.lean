import FunctionCertificate
import Binding

namespace Omega.FormationTyping.CertificateKeys
open Omega.Dependent Omega.KeyTable Omega.KeyFraming

-- The row reader has already decoded the index or sort payload. The table
-- supplies the ordered child trees separately, including children of binders.
inductive Fields where
  | empty
  | index (i : Nat)
  | universe (k : Dependent.Kind) (l : Level)
  | constant (ordinal : Nat) (levels : List Level)

abbrev Payload := Nat × Fields

def tree : Tm n → Tree Payload
  | .var i => .node (1,.index i.val) []
  | .univ k l => .node (2,.universe k l) []
  | .pi a b => .node (3,.empty) [tree a,tree b]
  | .lam a b => .node (4,.empty) [tree a,tree b]
  | .app f a => .node (5,.empty) [tree f,tree a]

theorem tree_injective (a b : Tm n) (eq : tree a = tree b) : a = b := by
  induction a <;> cases b <;> simp [tree,Fin.ext_iff] at eq ⊢ <;> solve
    | contradiction
    | exact eq
    | exact ⟨by solve_by_elim [eq.1],by solve_by_elim [eq.2]⟩

def statement (w T : Tm 0) : Statement (Tree Payload) := (0,[],[],tree w,tree T)

-- A finite depth limit can cause refusal. Every successful read records the
-- exact structural tree it consumed, including the scope of each occurrence.
def readTerm (fuel n : Nat) (raw : Tree Payload) : Option { t : Tm n // tree t = raw } := do
  match fuel,h : raw with
  | _+1,.node (1,.index i) [] =>
    if bound : i < n then return ⟨.var ⟨i,bound⟩,h.symm⟩ else none
  | _+1,.node (2,.universe k l) [] => return ⟨.univ k l,h.symm⟩
  | left+1,.node (3,.empty) [a,b] =>
    let ⟨domain,hd⟩ ← readTerm left n a
    let ⟨codomain,hc⟩ ← readTerm left (n+1) b
    return ⟨.pi domain codomain,by rw [h]; simp [tree,hd,hc]⟩
  | left+1,.node (4,.empty) [a,b] =>
    let ⟨domain,hd⟩ ← readTerm left n a
    let ⟨body,hb⟩ ← readTerm left (n+1) b
    return ⟨.lam domain body,by rw [h]; simp [tree,hd,hb]⟩
  | left+1,.node (5,.empty) [f,a] =>
    let ⟨fn,hf⟩ ← readTerm left n f
    let ⟨arg,ha⟩ ← readTerm left n a
    return ⟨.app fn arg,by rw [h]; simp [tree,hf,ha]⟩
  | _,_ => none

def readClosed (limit : Nat) (j : Statement (Tree Payload)) : Option (Tm 0 × Tm 0) := do
  guard (j.1.val == 0 && j.2.1.isEmpty && j.2.2.1.isEmpty)
  let w ← readTerm limit 0 j.2.2.2.1
  let T ← readTerm limit 0 j.2.2.2.2
  return (w.val,T.val)

theorem roots_read {result : Tm 0 × Tm 0} (ok : readClosed limit (statement w T) = some result) : result = (w,T) := by
  cases hw : readTerm limit 0 (tree w) with
  | none => simp [readClosed,statement,hw] at ok
  | some rw =>
    cases hT : readTerm limit 0 (tree T) with
    | none => simp [readClosed,statement,hw,hT] at ok
    | some rT =>
      simpa [readClosed,statement,guard,hw,hT,tree_injective _ _ rw.property,tree_injective _ _ rT.property] using ok.symm

def fields (w T : H) : Trailer H := (⟨[],by change 0 < 2^32; decide⟩,⟨[],by change 0 < 2^32; decide⟩,w,T)

def Written (codec : RowCodec Payload Bytes) (e : Encoding Payload) (w T : Tm 0) : Prop :=
  Ordered codec e.rows ∧ e.statement = some (statement w T)

-- The same theorem supplies the submitted packet and either independent
-- carrier key. A key uses its expected root for both writer handles.
theorem write_closed [DecidableEq H] (codec : CheckedRows Payload) (get : H → Node Payload H)
    (src : H → Tree Payload) (slots : LiveSlots H)
    (structural : ∀ h, src h = .node (get h).payload ((get h).children.map src))
    (legal : ∀ h, codec.legal (get h).payload (get h).children.length)
    (w T : H) (witness goal : Tm 0) (hw : src w = tree witness) (hT : src T = tree goal)
    (dag : ∀ h ∈ roots (fields w T), Acc (fun k p => k ∈ (get p).children) h) :
    ∃ s, ∃ e : Encoding Payload,
      Runs (advance codec.codec get src) (emptyWriter,(roots (fields w T)).map Step.visit) (s,[]) ∧
      e.rows = s.rows ∧ e.fields = mapFields (fun h => ⟨((s.byHandle h).getD 0) % 2^32,Nat.mod_lt _ (by decide)⟩) (fields w T) ∧
      Written codec.codec e witness goal := by
  obtain ⟨s,e,run,rows,_,trailer,order,_,meaning⟩ :=
    write_statement codec get src slots structural legal 0 (fields w T) dag
  exact ⟨s,e,run,rows,trailer,order,by simpa [statement,fields,hw,hT] using meaning⟩

theorem read_closed {codec : RowCodec Payload Bytes} (pr : Prefix codec) (api : Arena Payload A K) (start : A)
    (e : Encoding Payload) (written : Written codec e w T) (room : e.rows.length ≤ api.room start) :
    KeyBinding.structuralRead pr api start e.bytes = some (statement w T) :=
  (KeyBinding.read_after_write pr api start e written.1 room).trans written.2

def readAndCheck {codec : RowCodec Payload Bytes} (pr : Prefix codec) (api : Arena Payload A K)
    (start : A) (packet suppliedKey callerKey : Bytes) (limit : Nat) (finish : Tm 0 → Tm 0 → Option Nat) :
    Option Nat := do
  if suppliedKey ≠ callerKey then none else
    let j ← KeyBinding.structuralRead pr api start packet
    let (w,T) ← readClosed limit j
    finish w T

def receiveBytes {codec : RowCodec Payload Bytes} (pr : Prefix codec) (api : Arena Payload A K)
    (start : A) (packet suppliedKey callerKey : Bytes) (limit steps depth rounds fuel : Nat) : Option Nat :=
  readAndCheck pr api start packet suppliedKey callerKey limit
    (fun w T => Certificate.checkType 0 steps depth rounds .empty w T fuel)

-- Reading the transmitted packet identifies both roots. Two independently
-- written carriers bind the attached type to the caller's original goal.
theorem checked_original_roots {codec : RowCodec Payload Bytes} (pr : Prefix codec)
    (api : Arena Payload A K) (start : A) (packet suppliedKey callerKey : Encoding Payload)
    (input : Written codec packet witness attached)
    (key : Written codec suppliedKey attached attached)
    (caller : Written codec callerKey requested requested)
    (roomPacket : packet.rows.length ≤ api.room start) (roomKey : suppliedKey.rows.length ≤ api.room start)
    (roomCaller : callerKey.rows.length ≤ api.room start)
    (finish : Tm 0 → Tm 0 → Option Nat)
    (ok : readAndCheck pr api start packet.bytes suppliedKey.bytes callerKey.bytes limit finish = some left) :
    attached = requested ∧ finish witness requested = some left := by
  by_cases sameBytes : suppliedKey.bytes = callerKey.bytes
  case neg => simp [readAndCheck,sameBytes] at ok
  have keys := read_closed pr api start suppliedKey key roomKey
  rw [sameBytes,read_closed pr api start callerKey caller roomCaller] at keys
  have target := tree_injective _ _ (congrArg (fun x : Statement (Tree Payload) => x.2.2.2.2) (Option.some.inj keys).symm)
  subst requested
  cases parsed : readClosed limit (statement witness attached) with
  | none => simp [readAndCheck,sameBytes,read_closed pr api start packet input roomPacket,parsed] at ok
  | some roots =>
    obtain rfl := roots_read parsed
    exact ⟨rfl,by simpa [readAndCheck,sameBytes,read_closed pr api start packet input roomPacket,parsed] using ok⟩

theorem checked_packet_at_requested_key {codec : RowCodec Payload Bytes} (pr : Prefix codec)
    (api : Arena Payload A K) (start : A) (packet suppliedKey callerKey : Encoding Payload)
    (input : Written codec packet witness attached)
    (key : Written codec suppliedKey attached attached)
    (caller : Written codec callerKey requested requested)
    (roomPacket : packet.rows.length ≤ api.room start) (roomKey : suppliedKey.rows.length ≤ api.room start)
    (roomCaller : callerKey.rows.length ≤ api.room start)
    (ok : receiveBytes pr api start packet.bytes suppliedKey.bytes callerKey.bytes limit steps depth rounds fuel = some left) :
    attached = requested ∧ Declarative.Derives 0 .empty witness requested ∧
      Declarative.Sorted 0 .empty requested := by
  obtain ⟨target,accepted⟩ := checked_original_roots pr api start packet suppliedKey callerKey input key caller
    roomPacket roomKey roomCaller _ ok
  exact ⟨target,Certificate.check_sound 0 _ _ _ _ _ _ _ _ .empty accepted⟩

namespace Example
private abbrev V : Tm n := .univ .relevant (.lit 1)
private abbrev goal : Tm 0 := .pi V (.pi (.var 0) (.var 1))
private abbrev witness : Tm 0 := .lam V (.lam (.var 0) (.var 0))

theorem identity_packet {codec : RowCodec Payload Bytes} (pr : Prefix codec)
    (api : Arena Payload A K) (start : A) (packet : Encoding Payload) (key : Bytes)
    (input : Written codec packet witness goal) (room : packet.rows.length ≤ api.room start) :
    receiveBytes pr api start packet.bytes key key 8 12 12 8 0 = some 0 := by
  simp only [receiveBytes,readAndCheck,ne_eq,not_true_eq_false,ite_false,read_closed pr api start packet input room,
    Option.bind_eq_bind,Option.bind_some]
  rfl

theorem changed_key_refused {codec : RowCodec Payload Bytes} (pr : Prefix codec)
    (api : Arena Payload A K) (start : A) (different : a ≠ b) :
    receiveBytes pr api start payload a b limit steps depth rounds fuel = none := by
  simp [receiveBytes,readAndCheck,different]

theorem scoped_nodes :
    (readTerm 2 0 (.node (4,.empty) [.node (2,.universe .relevant (.lit 1)) [],.node (1,.index 0) []])).isSome ∧
    (readTerm 2 0 (.node (4,.empty) [.node (2,.universe .relevant (.lit 1)) [],.node (1,.index 1) []])).isNone ∧
    (readTerm 2 0 (.node (5,.empty) [.node (2,.universe .relevant (.lit 1)) [],.node (1,.index 0) []])).isNone := by decide
end Example

#print axioms tree_injective
#print axioms roots_read
#print axioms write_closed
#print axioms read_closed
#print axioms checked_original_roots
#print axioms checked_packet_at_requested_key
#print axioms Example.identity_packet
#print axioms Example.changed_key_refused
#print axioms Example.scoped_nodes
end Omega.FormationTyping.CertificateKeys
