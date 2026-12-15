-- Read a restricted PSIART v4 / PSITERM 325 prefix from byte zero.
-- The declaration positions are determined by consuming preceding fields.
-- Require a positive reading of an empty table or both process exits.
-- Other metadata is framed, not independently typechecked.
namespace Omega.Synchronization.Compiler.ExitWire

structure Cursor where
  bytes : ByteArray
  pos : Nat
  limit : Nat
  names : Nat := 0

abbrev Read := StateT Cursor (Except String)

def need (b : Bool) (msg : String) : Read Unit := do
  if !b then throw s!"{msg} at {(← get).pos}"

def byte : Read Nat := do
  let c ← get
  need (c.pos < c.limit) "section overrun"
  let some v := c.bytes[c.pos]? | throw "unexpected end"
  set {c with pos := c.pos + 1}
  return v.toNat

def word16 : Read Nat := do return (← byte) + 256 * (← byte)
def word32 : Read Nat := do return (← word16) + 65536 * (← word16)
def word64 : Read Nat := do return (← word32) + 4294967296 * (← word32)
def tag (n : Nat) : Read Unit := do
  let b ← byte
  if b != n then throw s!"expected {n}, got {b} at {(← get).pos - 1}"

def flag : Read Bool := do
  let b ← byte
  need (b ≤ 1) "invalid flag"
  return b == 1

def skip (n : Nat) : Read Unit := do
  let c ← get
  need (c.pos + n ≤ c.limit && c.limit ≤ c.bytes.size) "truncated field"
  set {c with pos := c.pos + n}

def blob : Read Unit := do skip (← word32)
def digest : Read Unit := skip 32
def ident : Read Unit := do need ((← word32) < (← get).names) "unknown name"
def nonzero : Read Unit := do need ((← word64) != 0) "zero ID"

-- Every supported row has at least one byte.
def count : Read Nat := do
  let n ← word32
  let c ← get
  need (n ≤ 65536 && c.pos + n ≤ c.limit) "invalid table length"
  return n

def table (row : Read Unit) : Read Unit := do
  for _ in [0:(← count)] do row

def indexList : Read Unit := do skip (4 * (← count))

def emptyLists (n : Nat) : Read Unit := do
  for _ in [0:n] do need ((← word32) == 0) "unsupported table"

private def scopeText : Read Unit := do
  let n ← word32
  need (n ≤ 1048576) "oversize proof scope text"
  let c ← get
  skip n
  need (String.fromUTF8? (c.bytes.extract c.pos (c.pos + n))).isSome "invalid proof scope text"

private def scopeDigest : Read Unit := do
  let c ← get
  digest
  need ((c.bytes.extract c.pos (← get).pos).data.any (· != 0)) "empty commitment or package"

-- callable-encoding/src/machine_declarations.rs
private def declarationFields : Read Unit := do
  ident; ident; ident -- machine, state, semantic declaration
  table ident -- parameter types
  ident; ident -- callable and result type
  scopeDigest
  tag 0; tag 0 -- no published suspension or blocking

-- A checked boundary must have an ordinary, unextended declaration.
def declaration : Read Unit := do
  declarationFields
  tag 0

-- Proof scope also accepts specialization without capture. The extension
-- mask is exactly 0 or 1, excluding crypto rounds and unknown bits.
private def scopeDeclaration : Read Unit := do
  declarationFields
  if ← flag then
    for _ in [0:4] do -- template, entry, callable and semantic declaration
      let i ← word32
      need (0 < i && i < (← get).names) "missing specialization identity"
    scopeDigest -- template commitment
    tag 0 -- no capture

private def scopeHeader : Read Unit := do
  discard word32 -- declaration
  tag 1; ident -- resolved callable
  if ← flag then scopeDigest -- provider package
  discard flag; discard flag -- product eligible, supplies checked body
  emptyLists 1 -- type parameters
  tag 1 -- available compiler evaluation declaration
  scopeText
  let owner ← byte
  need (1 ≤ owner && owner ≤ 5) "unknown compiler evaluation custody"
  if owner == 1 then
    tag 1 -- package custody requires a present package key
    scopeDigest
  table scopeText -- service names
  tag 0; tag 0 -- no suspension or blocking
  discard flag; discard flag -- local termination and entry requirements
  tag 0 -- no linear carrier
  if ← flag then scopeText -- invocation refusal
  tag 1; emptyLists 1 -- no authority requests
  if ← flag then emptyLists 1 else scopeText -- synchronous targets or diagnostic

-- module_wire/proofs/proof_scope_wire.rs. These summaries frame the
-- declaration table. Boundary references are cross-checks, never grants.
def proofScope : Read (List Nat) := do
  table do
    tag 2 -- callable declaration
    scopeDeclaration
  table scopeHeader
  let mut ids := []
  for _ in [0:(← count)] do
    discard word32
    let kind ← byte
    need (kind == 1 || kind == 2) "unknown proof callable"
    let id ← word64
    need (id != 0) "zero callable ID"
    if kind == 2 then ids := id :: ids -- calls/callable_wire.rs
  discard flag -- has obligations
  tag 0 -- no unscoped recipe
  table do
    discard word32
    indexList; indexList; indexList -- states, binders, dynamic realizations
    discard flag -- product selected
  table do
    discard word32
    indexList; indexList -- declaration dependencies and signatures
  indexList; indexList -- declarations and obligation owners
  table do discard word32; discard word32 -- provider candidate pair
  table do
    discard word32 -- machine
    table do
      discard word32; discard word32 -- binder, callee
      discard word32; discard word32 -- state, operator
      emptyLists 1 -- static binding forest
    emptyLists 1 -- cleanup
  emptyLists 2 -- recursive components and pending evaluation conditions
  return ids.reverse

private def magic (s : String) : Read Unit := do
  for b in s.toUTF8.data do tag b.toNat

-- Reject every other artifact format. The semantic cursor cannot read
-- optimizer, debug or publication bytes as declaration evidence.
def envelope : Read (Nat × List Nat) := do
  magic "PSIART"; tag 0; tag 0
  need ((← word16) == 4) "unsupported artifact"
  let body ← word64
  let optimization ← word64
  let debug ← if ← flag then word64 else pure 0
  let publication ← word64
  let c ← get
  need (c.pos + body + optimization + debug + publication == c.bytes.size &&
        optimization > 0 && publication > 0) "bad section lengths"
  set { c with limit := c.pos + body }
  magic "PSITERM"; tag 0
  need ((← word16) == 325 && (← word16) == 143) "unsupported semantic vocabulary"
  tag 1; tag 1 -- present machine entry
  let entry ← word64
  need (entry != 0) "missing entry"
  let names ← count
  need (names > 0) "empty identity table"
  modify fun c => { c with names }
  for i in [0:names] do
    let n ← word32
    need ((n == 0) == (i == 0)) "empty identity"
    skip n
  emptyLists 5 -- theorem parameters, applications, citations, indexed theorems, carriers
  emptyLists 2 -- identity formations and proof bytes
  emptyLists 8 -- scalar qualification catalog
  emptyLists 3 -- quotient representations, operations, adaptations
  tag 0; emptyLists 1 -- no folded target or dependencies
  emptyLists 4 -- scalar applications, ranges, predicates and completions
  return (entry, ← proofScope)

-- Restricted PSITERM 325 framing. IDs are ordered in each catalog. References
-- into other catalogs and the truth of clauses remain separate obligations.
private def orderedRows (before after : Read Unit) : Read Unit := do
  let mut last := 0
  for _ in [0:(← count)] do
    before
    let id ← word64
    need (last < id) "zero or unordered declaration ID"
    last := id
    after

private def expect32 (n : Nat) : Read Unit := do
  need ((← word32) == n) "unexpected length or term handle"

private def intKind (kind width : Nat) : Read Unit := do
  tag kind
  need ((← word16) == width) "unsupported integer width"

private def typeScalar : Read Unit := do
  match ← byte with
  | 1 => pure () -- Boolean
  | 2 =>
    let k ← byte
    let w ← word16
    need ((k == 1 && w == 32) || ((k == 2 || k == 3) && w == 64))
      "expected i32, u64 or address64"
  | _ => throw "unsupported structural scalar"

-- structural_wire/{structural_type_wire,structural_field_wire}.rs
private def sharedBytes : Read Unit := do tag 1; tag 2 -- borrowed, shared

private def fields : Read Unit := orderedRows (pure ()) do
  ident; ident
  tag 1 -- relevant
  if ← flag then nonzero -- inline carrier
  match ← byte with
  | 1 => typeScalar
  | 2 => nonzero
  | 7 => sharedBytes; tag 1 -- ValidUtf8
  | _ => throw "unsupported structural field"

private def cases : Read Unit := orderedRows ident do ident; fields

-- terms/{proposition,scalar,integer}.rs. Only the indicated postorder trees
-- are supported. Check all row counts, arities and zero-based child handles.
private def fieldTerm (kind : Nat) (inCase := false) : Read Unit := do
  expect32 1; tag 35 -- integer field in current version
  nonzero
  if inCase then
    expect32 2; tag 3; nonzero
  else expect32 1
  tag 1; nonzero
  intKind kind 64

private def unsignedTerm : Read Unit := do
  expect32 1; tag 3; intKind 2 64
  tag 2; discard word64
  need ((← word64) == 0) "literal exceeds u64"

private def membership : Read Unit := do
  tag 13; nonzero; emptyLists 1; nonzero -- root, path, case

private def clauses (isSum : Bool) : Read Unit := do
  let n ← count
  need (n > 0) "empty requires wrapper"
  for _ in [0:n] do
    if isSum then
      expect32 6
      membership
      tag 6; unsignedTerm; fieldTerm 2 true
      tag 6; fieldTerm 2 true; unsignedTerm
      membership
      tag 7; expect32 3; expect32 1; expect32 2; expect32 3 -- conjunction
      tag 10; expect32 2; expect32 0; expect32 4 -- disjunction
    else
      expect32 1
      match ← byte with
      | 2 => pure () -- Falsehood
      | 6 => fieldTerm 2; unsignedTerm -- field ≤ literal
      | _ => throw "unsupported record clause"

private def typeRows : Read Unit := orderedRows (tag 0) do -- no quotient carrier
  ident; ident
  let linear ← flag
  tag (if linear then 0 else 1) -- no-code cleanup
  tag (if linear then 0 else 1) -- descriptor cleanup
  tag 0 -- no erased lifetimes
  let mult ← byte
  need (if linear then mult == 3 else mult == 1 || mult == 2) "unsupported multiplicity"
  tag 0 -- no nominal cleanup
  match ← byte with
  | 1 => fields -- packed
  | 2 => nonzero; tag 0; discard word64 -- literal array extent
  | 3 => cases
  | 4 => sharedBytes
  | 6 => typeScalar
  | 17 => tag 1; fields; clauses false
  | 18 => cases; clauses true
  | _ => throw "unsupported structural type"

private def projectionString : Read Unit := do
  let n ← count
  let c ← get
  skip n
  need (String.fromUTF8? (c.bytes.extract c.pos (c.pos + n))).isSome "invalid projection string"

private def embedding : Read Unit := do
  tag 2; expect32 1; projectionString -- single field path

-- declaration-encoding/src/{domains,content_projections}.rs
private def intervalProjection : Read Unit := do
  nonzero; discard word64 -- content domain, fingerprint
  tag 1; projectionString -- interval set algebra
  tag 1 -- interval set expression
  table do
    expect32 1; embedding
    expect32 3; embedding; embedding
    tag 5; expect32 0; expect32 1 -- add

private def domains : Read Unit := orderedRows (pure ()) do
  nonzero -- semantic domain
  tag 1; emptyLists 1 -- explicit empty required memberships
  tag 1 -- complete predicate theory
  ident; nonzero; ident -- identity, carrier, subject identity
  tag 1; nonzero; expect32 1 -- predicate subject and one proposition row
  match ← byte with
  | 4 =>
    expect32 1; tag 39; tag 1; nonzero; emptyLists 1 -- ValidUtf8(root)
    expect32 1; tag 2; tag 1 -- Boolean true
    tag 1; tag 0 -- byte predicate, no projection
  | 16 =>
    expect32 3
    tag 7; fieldTerm 3 -- embedded address
    tag 7; fieldTerm 2 -- embedded u64
    tag 3; expect32 0; expect32 1 -- add
    expect32 1; tag 1; tag 0; discard word64; discard word64 -- positive u128 literal
    tag 0; tag 1; intervalProjection
  | _ => throw "unsupported structural domain predicate"
  if ← flag then emptyLists 1 -- no establishment routes
  tag 0 -- no access policy

private def serviceIds : Read Unit := orderedRows (pure ()) (pure ())

-- module_wire/module_wire.rs, structural_types through reborrow_restored_call_uses.
-- Leave boundary_machines (including its u32 count) to the next reader.
def structural : Read Unit := do
  typeRows
  emptyLists 1 -- structural referents
  domains
  let changes ← count
  need (changes ≤ 1) "unsupported qualification change table"
  if changes == 1 then
    nonzero; nonzero; discard word32 -- machine, edge, argument
    nonzero; nonzero; emptyLists 1 -- source, destination, no establishments
  orderedRows (pure ()) do ident; serviceIds -- services and parents
  serviceIds -- concrete root service reach
  emptyLists 1 -- no installation dependencies
  emptyLists 4 -- view and lifecycle plans, view inputs and restored call uses

structure Declarations where
  entry : Nat
  publicId : Nat
  primitive : Nat
  requirement : Nat
  requirementPos : Nat
  deriving Repr, DecidableEq

private def header : Read Nat := do
  let id ← word64
  need (id != 0) "empty boundary"
  tag 1 -- checked declaration present
  digest; declaration
  emptyLists 1 -- method arguments
  return id

private def signature (kind : Nat) : Read Unit := do
  tag 0 -- no numeric intrinsic
  ident; ident -- callable and owner
  tag 0; tag kind; tag 1 -- callable, trait or machine, process exit
  tag 1; tag 0 -- unconditional, no attachment
  need ((← word32) == 1) "expected one argument"
  tag 0 -- scalar parameter order
  need ((← word32) == 1) "expected one scalar"
  tag 2; tag 1 -- fixed signed integer
  need ((← word16) == 32) "expected i32"
  emptyLists 2 -- crash routes and structural parameters
  tag 2; nonzero; tag 2 -- affine structural result
  emptyLists 3 -- qualifications, paths, reference regions
  if ← flag then emptyLists 1 -- lifetimes
  emptyLists 4 -- requirements, qualifications, membership pre/post
  emptyLists 3 -- scalar domain, pre/post
  emptyLists 3 -- reference outputs, local roots, content guarantees
  table nonzero -- fixed services
  tag 0 -- no installation-bound reach
  if ← flag then nonzero -- owning service
  table nonzero -- published service ceiling
  emptyLists 1 -- synchronous entries

-- This first profile has exactly a public provider and a sealed process
-- exit primitive. Parse each entire record to locate its successor.
private def boundaries (entry : Nat) : Read Declarations := do
  let publicId ← header
  tag 0 -- provider
  signature 1
  let primitive ← header
  need (publicId < primitive) "unordered boundary IDs"
  tag 10; tag 0 -- hosted primitive, ProcessExit
  let requirementPos := (← get).pos
  let requirement ← word64
  need (requirement == publicId) "wrong public exit requirement"
  signature 0
  return ⟨entry,publicId,primitive,requirement,requirementPos⟩

-- Keep an unsupported or truncated prefix distinct from an observed zero
-- count. The entry and count position come from this same traversal.
inductive Catalog where
  | empty (entry countPos : Nat)
  | exits (d : Declarations)
  deriving Repr, DecidableEq

def Catalog.expected : Catalog → List Nat
  | .empty .. => []
  | .exits d => [d.publicId, d.primitive]

-- Read both lists from one cursor. Even if the physical count is
-- cleared, earlier references to boundary callables must not disappear.
def observe : Read (List Nat × Catalog) := do
  let (entry, ids) ← envelope
  structural
  let pos := (← get).pos
  match ← word32 with
  | 0 =>
    emptyLists 1 -- the no-boundary subset also has no calling signatures
    return (ids, .empty entry pos)
  | 2 => return (ids, .exits (← boundaries entry))
  | _ => throw s!"unsupported boundary count at {pos}"

def reconcile (reading : List Nat × Catalog) : Option Catalog :=
  if reading.1 = reading.2.expected then some reading.2 else none

def catalog? (bytes : ByteArray) : Option Catalog :=
  match observe.run ⟨bytes,0,bytes.size,0⟩ with
  | .error _ => none
  | .ok (reading, _) => reconcile reading

theorem agreement {bytes result} (h : catalog? bytes = some result) :
    ∃ next, observe.run ⟨bytes,0,bytes.size,0⟩ = .ok ((result.expected, result), next) := by
  unfold catalog? at h
  split at h
  · contradiction
  next pair state read =>
    rcases pair with ⟨ids, table⟩
    simp only [reconcile] at h
    split at h
    next matchIds =>
      cases Option.some.inj h
      exact ⟨state, by simpa [matchIds] using read⟩
    · contradiction

-- Keep the exit-only diagnostic distinct from the admission decision.
def readCatalog : Read Catalog := do
  let some table := reconcile (← observe) | throw "scope and boundary table disagree"
  return table

def readDeclarations : Read Declarations := do
  let .exits d ← readCatalog | throw "expected two exit declarations"
  return d

def decode? (bytes : ByteArray) : Option Declarations := do
  let .exits d ← catalog? bytes | none
  return d

#print axioms agreement

end Omega.Synchronization.Compiler.ExitWire
