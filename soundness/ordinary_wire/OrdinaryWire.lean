import Framing
import StoredGraph

namespace Omega.Strengthening.OrdinaryWire
open Omega.KeyFraming ArenaGrants
abbrev Bytes := Omega.KeyTable.Bytes

inductive Row where
  | var (i : Word) | univ (level : Word) | name (i : Word)
  | pi (domain codomain : Word) | lam (domain body : Word) | app (fn arg : Word)

def toTermRow : Row → TermRow Nat
  | .var i => .variable i.val
  | .univ l => .sort l.val
  | .name i => .constant i.val
  | .pi a b => .pi a.val b.val
  | .lam a b => .lambda a.val b.val
  | .app a b => .apply a.val b.val

def rowPut (r : Row) (tail : Bytes) : Bytes := match r with
  | .var i => 1 :: word.put i tail
  | .univ l => 2 :: 1 :: 1 :: word.put l tail
  | .name i => 20 :: word.put i (word.put 0 tail)
  | .pi a b => 3 :: word.put a (word.put b tail)
  | .lam a b => 4 :: word.put a (word.put b tail)
  | .app a b => 5 :: word.put a (word.put b tail)

def two (make : Word → Word → Row) (bs : Bytes) : Option (Row × Bytes) := do
  let (a,bs) ← word.get bs
  let (b,bs) ← word.get bs
  return (make a b,bs)

def rowGet : Read Row
  | 1 :: bs => (word.get bs).map fun (i,rest) => (.var i,rest)
  | 2 :: 1 :: 1 :: bs => (word.get bs).map fun (l,rest) => (.univ l,rest)
  | 20 :: bs => do
    let (i,bs) ← word.get bs
    let (count,rest) ← word.get bs
    if count = 0 then some (.name i,rest) else none
  | 3 :: bs => two .pi bs
  | 4 :: bs => two .lam bs
  | 5 :: bs => two .app bs
  | _ => none

def rowCodec : Codec Row := ⟨rowPut,rowGet,by
  intro r tail
  cases r <;> simp [rowGet,rowPut,two,word.ok]⟩

abbrev DeclFields := Word × Option Word

def declCodec : Codec DeclFields where
  put d tail := word.put 0 (word.put d.1 ((optional word).put d.2 (0 :: tail)))
  get bs := do
    let (arity,bs) ← word.get bs
    let (ty,bs) ← word.get bs
    let (body,bs) ← (optional word).get bs
    match arity.val,bs with
    | 0, 0 :: rest => some ((ty,body),rest)
    | _, _ => none
  ok := by rintro ⟨t,b⟩ tail; simp [word.ok,(optional word).ok]

structure Input where
  rows : Small Row
  decls : Small DeclFields
  witness : Word
  expected : Word

def Input.raw (x : Input) : StoredGraph.Raw :=
  ⟨x.rows.val.map toTermRow,x.decls.val.map (fun (t,b) => ⟨t.val,b.map Fin.val⟩),
   x.witness.val,x.expected.val⟩

-- The zero words are the certificate universe arity and the closed context.
-- A nonempty suffix belongs to a different envelope.
def bytes (x : Input) : Bytes :=
  magic ++ word.put 0 ((counted rowCodec).put x.rows ((counted declCodec).put x.decls
    (word.put 0 (word.put x.witness (word.put x.expected [])))))

def scan (b : Bytes) : Option StoredGraph.Raw := do
  let b ← header b
  let (arity,b) ← word.get b
  let (rows,b) ← (counted rowCodec).get b
  let (decls,b) ← (counted declCodec).get b
  let (ctx,b) ← word.get b
  let (w,b) ← word.get b
  let (e,tail) ← word.get b
  if arity = 0 ∧ ctx = 0 ∧ tail.isEmpty then return (Input.mk rows decls w e).raw else none

theorem scan_bytes (x : Input) : scan (bytes x) = some x.raw := by
  simp [bytes,scan,header_ok,word.ok,(counted rowCodec).ok,(counted declCodec).ok]

theorem same_input (x y : Input) (eq : bytes x = bytes y) : x.raw = y.raw :=
  Option.some.inj ((scan_bytes x).symm.trans (eq ▸ scan_bytes y))

-- These concatenated chunks are the Verus ordinary_bytes postcondition.
def wordBytes (w : Word) := word.put w []
def rowChunk (r : Row) := rowPut r []
def declChunk (d : DeclFields) := declCodec.put d []

theorem word_layout (n : Word) :
    wordBytes n = [n.val.toUInt8,(n.val / 256).toUInt8,(n.val / 65536).toUInt8,(n.val / 16777216).toUInt8] := rfl

theorem decl_layout (d : DeclFields) :
    declChunk d = wordBytes 0 ++ wordBytes d.1 ++ match d.2 with
      | none => [0,0]
      | some h => [1] ++ wordBytes h ++ [0] := by
  obtain ⟨ty,b⟩ := d; cases b <;> rfl

theorem row_chunk (r : Row) (tail : Bytes) : rowPut r tail = rowChunk r ++ tail := by
  cases r <;> rfl

theorem decl_chunk (d : DeclFields) (tail : Bytes) : declCodec.put d tail = declChunk d ++ tail := by
  obtain ⟨t,b⟩ := d; cases b <;> rfl

private theorem chunks (c : Codec α) (f : α → Bytes) (ok : ∀ x bs,c.put x bs = f x ++ bs)
    (xs : List α) (tail : Bytes) : xs.foldr c.put tail = xs.flatMap f ++ tail := by
  induction xs with
  | nil => rfl
  | cons row _ ih => simp [ok,ih,List.append_assoc]

private theorem word_chunk (v : Word) (bs : Bytes) : word.put v bs = wordBytes v ++ bs := rfl

theorem byte_layout (x : Input) :
    bytes x = magic ++ wordBytes 0 ++ wordBytes ⟨x.rows.val.length,x.rows.property⟩ ++
      x.rows.val.flatMap rowChunk ++ wordBytes ⟨x.decls.val.length,x.decls.property⟩ ++
      x.decls.val.flatMap declChunk ++ wordBytes 0 ++ wordBytes x.witness ++ wordBytes x.expected := by
  simp only [bytes,counted,chunks rowCodec rowChunk row_chunk,chunks declCodec declChunk decl_chunk,
    word_chunk,List.append_assoc,List.append_nil]

theorem authorized_from_wire {x : Input} (layout : b = bytes x)
    (ok : (scan b).bind (fun raw => StoredGraph.authorized raw fuel grants) = some (r,found)) :
    StoredGraph.authorized x.raw fuel grants = some (r,found) := by
  simpa [layout,scan_bytes] using ok

theorem wire_grants {r : StoredGraph.Reconstructed} {grants found : List Nat}
    (ok : (scan (bytes x)).bind (fun raw => StoredGraph.authorized raw fuel grants) = some (r,found))
    (wf : GoodSig (StoredGraph.signature r.graph))
    (checked : Checks (StoredGraph.signature r.graph) .empty r.witness r.expected)
    (formed : Checks (StoredGraph.signature r.graph) .empty r.expected (.univ sortLevel))
    (goal : Conv (StoredGraph.signature r.graph) r.expected (GlobalTerms.ordinaryBottom level)) :
    ∃ i d physical, Needed (StoredGraph.signature r.graph) .empty r.witness r.expected i ∧
      StoredGraph.signature r.graph i = some d ∧ d.body = none ∧
      x.raw.declarations[i]? = some physical ∧ physical.body = none ∧ i ∈ found ∧ i ∈ grants := by
  rw [scan_bytes] at ok
  exact StoredGraph.reconstructed_convertible_needs_grant ok wf checked formed goal

#print axioms scan_bytes
#print axioms same_input
#print axioms word_layout
#print axioms decl_layout
#print axioms byte_layout
#print axioms authorized_from_wire
#print axioms wire_grants
end Omega.Strengthening.OrdinaryWire
