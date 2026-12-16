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

private def readText : Read String := do
  let n ← word32
  need (n ≤ 1048576) "oversize proof scope text"
  let c ← get
  skip n
  let some text := String.fromUTF8? (c.bytes.extract c.pos (c.pos + n)) |
    throw "invalid proof scope text"
  return text

private def scopeText : Read Unit := discard readText

private def scopeDigest : Read ByteArray := do
  let c ← get
  digest
  let key := c.bytes.extract c.pos (← get).pos
  need (key.data.any (· != 0)) "empty commitment or package"
  return key

private def scopeName : Read Nat := do
  let name ← word32
  need (name < (← get).names) "unknown name"
  return name

-- callable-encoding/src/machine_declarations.rs
structure CallFields where
  machine : Nat
  state : Nat
  semantic : Nat
  callable : Nat
  contract : ByteArray

private def declarationFields : Read CallFields := do
  let machine ← scopeName
  let state ← scopeName
  let semantic ← scopeName
  table ident -- parameter types
  let name ← scopeName
  ident -- result type
  let contract ← scopeDigest
  tag 0 -- no published suspension
  return ⟨machine,state,semantic,name,contract⟩

structure ScopeDecl where
  fields : CallFields
  mayBlock : Bool
  specialized : Bool
  encoded : ByteArray

structure ScopeHeader where
  package : Option ByteArray
  eligible : Bool
  supplied : Bool
  evaluation : String

structure ScopePlan where
  callables : List (Nat × Nat × Nat)
  candidates : List (Nat × Nat)
  calls : List (Nat × List Nat)

def ScopePlan.boundaries (p : ScopePlan) : List Nat :=
  p.callables.filterMap fun (_,kind,id) => if kind == 2 then some id else none

structure ServiceScope where
  rows : Array (ScopeDecl × ScopeHeader)
  plan : ScopePlan

-- A checked exit boundary must have an ordinary, unextended declaration.
def declaration : Read Unit := do
  discard declarationFields
  tag 0; tag 0 -- no blocking or extension flags

-- Proof scope also accepts specialization without capture. The extension
-- mask is exactly 0 or 1, excluding crypto rounds and unknown bits.
private def scopeDeclaration : Read ScopeDecl := do
  tag 2 -- callable declaration
  let start ← get
  let fields ← declarationFields
  let mayBlock ← flag
  let specialized ← flag
  if specialized then
    for _ in [0:4] do -- template, entry, callable and semantic declaration
      let i ← word32
      need (0 < i && i < (← get).names) "missing specialization identity"
    discard scopeDigest -- template commitment
    tag 0 -- no capture
  return ⟨fields,mayBlock,specialized,start.bytes.extract start.pos (← get).pos⟩

-- Only the console metadata reader can frame a local request. AuthorityRequest
-- contains two present ProviderPackage values. This check conveys no authority.
private def localRequest (package : Option ByteArray) : Read Unit := do
  let some key := package | throw "authority request without package"
  tag 1
  need ((← scopeDigest) == key) "authority requester differs from package"
  tag 1
  need ((← scopeDigest) == key) "authority owner differs from package"

private def scopeHeader (expected : Option (Nat × Nat × Bool)) (localOnly := false) (storage := false) :
    Read ScopeHeader := do
  let id ← word32
  tag 1 -- resolved callable
  let name ← scopeName
  let package ← if ← flag then some <$> scopeDigest else pure none
  let eligible ← flag
  let supplied ← flag
  emptyLists 1 -- type parameters
  tag 1 -- available compiler evaluation declaration
  let evaluation ← readText
  let owner ← byte
  need (1 ≤ owner && owner ≤ 5) "unknown compiler evaluation custody"
  if owner == 1 then
    tag 1 -- package custody requires a present package key
    let key ← scopeDigest
    if expected.isSome then need (some key == package) "inconsistent header custody"
  if localOnly then emptyLists 1 else table scopeText -- service names
  tag 0 -- no suspension
  let mayBlock ← flag
  match expected with
  | none => need (!mayBlock) "blocking evaluation outside console profile"
  | some row => need (row == (id, name, mayBlock)) "proof header disagrees with declaration"
  discard flag; discard flag -- local termination and entry requirements
  if storage then
    if ← flag then scopeText -- optional linear carrier
  else tag 0
  if ← flag then scopeText -- invocation refusal
  tag 1 -- resolved selections
  match ← count with
  | 0 => pure ()
  | 1 =>
    need (!localOnly && expected.isSome && owner == 1) "unexpected authority request"
    localRequest package
  | _ => throw "multiple authority requests"
  if ← flag then emptyLists 1 else scopeText -- synchronous targets or diagnostic
  return ⟨package,eligible,supplied,evaluation⟩

-- module_wire/proofs/proof_scope_wire.rs. These summaries frame the
-- declaration table. Boundary references are cross-checks, never grants.
private def scopePlan : Read ScopePlan := do
  let mut callables := []
  for _ in [0:(← count)] do
    let index ← word32
    let kind ← byte
    need (kind == 1 || kind == 2) "unknown proof callable"
    let id ← word64
    need (id != 0) "zero callable ID"
    callables := (index,kind,id) :: callables -- calls/callable_wire.rs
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
  let mut candidates := []
  for _ in [0:(← count)] do
    candidates := (← word32, ← word32) :: candidates
  let mut calls := []
  for _ in [0:(← count)] do
    let machine ← word32
    let mut targets := []
    for _ in [0:(← count)] do
      -- Only direct declaration references. A binder, state or operator
      -- requires resolving another target before this summary can be used.
      need ((← word32) == 0) "unsupported call binder"
      let callee ← word32
      need ((← word32) == 0 && (← word32) == 0) "unsupported state or operator call"
      emptyLists 1 -- static binding forest
      targets := callee :: targets
    emptyLists 1 -- cleanup
    calls := (machine, targets.reverse) :: calls
  emptyLists 2 -- recursive components and pending evaluation conditions
  return ⟨callables.reverse,candidates.reverse,calls.reverse⟩

private def localScope : Read ScopePlan := do
  table do
    need (!(← scopeDeclaration).mayBlock) "blocking declaration outside console profile"
  table (discard (scopeHeader none))
  scopePlan

def proofScope : Read (List Nat) := ScopePlan.boundaries <$> localScope

-- Retain the declaration-to-callable map and provider candidate pairs.
-- These are checked independently of the extracted report and dispatch.
private def serviceProofScope (storage : Bool) : Read ServiceScope := do
  let n ← count
  let mut decls := #[]
  for _ in [0:n] do decls := decls.push (← scopeDeclaration)
  need ((← count) == n) "incomplete proof headers"
  let mut rows := #[]
  for decl in decls do
    let header ← scopeHeader (some (rows.size + 1, decl.fields.callable, decl.mayBlock)) false storage
    rows := rows.push (decl,header)
  return ⟨rows, ← scopePlan⟩

def consoleProofScope := serviceProofScope false

-- codecs/term_wire.rs, scalar_qualification_wire::Catalog. Check singleton
-- sets and vacuous completions with matching value coercions. This checks
-- framing and local references. Assignment of the correct domain to each
-- value, machine and edge still requires validation against the bodies.
private def qualificationEdge (previous : Nat × Nat) : Read (Nat × Nat) := do
  let machine ← word64
  let edge ← word64
  need (machine != 0 && edge != 0 &&
        (previous.1 < machine || (previous.1 == machine && previous.2 < edge)))
    "zero or unordered scalar qualification edge"
  return (machine, edge)

private def qualificationValues : Read (Nat × Nat) := do
  let source ← word64
  let destination ← word64
  need (source != 0 && destination != 0 && source != destination) "invalid scalar value transfer"
  return (source, destination)

private def qualificationBody (domains : List Nat) (canonicalSets := false) : Read Unit := do
  let mut last := (0, 0)
  let mut returns := []
  for _ in [0:(← count)] do
    let key ← qualificationEdge last
    let values ← qualificationValues
    tag 1 -- completion
    need ((← word32) == 0) "unsupported completion argument"
    need (domains.contains (← word64)) "unknown return domain"
    need ((← count) == 1) "expected one scalar origin"
    tag 2 -- vacuous
    returns := (key, values) :: returns
    last := key
  need ((← count) == domains.length) "expected one scalar qualification set per domain"
  for domain in domains do
    let set ← word64
    need (set != 0 && ((!canonicalSets && domains.length == 1) || set == domain)) "unexpected set ID"
    need ((← count) == 1 && (← word64) == domain) "expected singleton domain set"
  emptyLists 2 -- field and primitive qualifications
  let mut pending := returns.reverse
  last := (0, 0)
  for _ in [0:(← count)] do
    let key ← qualificationEdge last
    need ((← word32) == 0) "unsupported coercion argument"
    let values ← qualificationValues
    if let (expected, pair) :: tail := pending then
      if key == expected then
        need (values == pair) "mismatched scalar completion"
        pending := tail
    last := key
  need pending.isEmpty "missing scalar completion coercion"
  emptyLists 2 -- float and integer entry ranges

-- Original service profile: empty or one unrestricted u64 domain.
private def baseQualifications : Nat → Read Unit
  | 0 => emptyLists 7
  | 1 => do
    let domain ← word64
    need (domain != 0) "zero scalar domain"
    nonzero -- semantic domain
    tag 1; emptyLists 1 -- explicit empty required memberships
    let identity ← word32
    need (0 < identity && identity < (← get).names) "unknown scalar domain name"
    tag 2; tag 2 -- unsigned integer
    need ((← word16) == 64) "unsupported scalar domain width"
    tag 0; tag 0; tag 0 -- no predicate, establishment routes or access policy
    qualificationBody [domain]
  | _ => throw "unsupported scalar qualification catalog"

def scalarQualifications : Read Unit := do baseQualifications (← count)

-- Retain identity spans rather than trusting indices supplied by a report.
abbrev Identities := Array (Nat × Nat)

-- Match both the toolchain declaration and its instantiated carrier.
-- Escaping happens at each level of the nominal declaration.
private def scalarEscape (s : String) : String :=
  (((s.replace "\\" "\\\\").replace "(" "\\(").replace ")" "\\)").replace "," "\\,"

private def scalarName (kind ty : String) : String :=
  let formal := scalarEscape s!"nominal(toolchain-owner,path({kind}::T))"
  let decl := scalarEscape s!"declaration(path({kind}),owner(named(name({formal}))))"
  let owner := "fbd4ef0e323410235564cc6e711d899f825bf74700242a8dcec5ee6cd260e239"
  let nominal := scalarEscape s!"nominal(toolchain-source-owner(32:{owner}),path({decl}))"
  let carrier := scalarEscape s!"compiler-type(atom({ty}))"
  s!"generic(name({nominal}),named(name({carrier})))"

-- The additional output profile uses exactly local IDs 1,2 with semantic
-- IDs 4,5. No predicate, establishment routes or access policy.
private def outputDomain (names : Identities) (id : Nat) : Read (String × Nat × Nat) := do
  need ((← word64) == id && (← word64) == id + 3) "wrong scalar domain identity"
  tag 1; emptyLists 1
  let some (pos,n) := names[← scopeName]? | throw "unknown domain name"
  let some name := String.fromUTF8? ((← get).bytes.extract pos (pos+n)) | throw "bad domain name"
  tag 2 -- integer
  let sign ← byte
  let width ← word16
  tag 0; tag 0; tag 0
  return (name,sign,width)

-- The count selects a single reader. A failed two-domain read never
-- falls back to the original reader, even on a truncated catalog.
private def outputQualifications (names : Identities) : Read Unit := do
  let n ← count
  if n != 2 then return ← baseQualifications n
  let a ← outputDomain names 1
  let b ← outputDomain names 2
  need ((a == (scalarName "Trapping" "u64",2,64) && b == (scalarName "Wrapping" "i32",1,32)) ||
        (a == (scalarName "Saturating" "u8",2,8) && b == (scalarName "Wrapping" "u8",2,8)))
    "unsupported scalar domain pair"
  qualificationBody [1,2]

private def magic (s : String) : Read Unit := do
  for b in s.toUTF8.data do tag b.toNat

-- Reject every other artifact format. The semantic cursor cannot read
-- optimizer, debug or publication bytes as declaration evidence.
private def envelopeWith {α β : Type} (scalars : Identities → Read β) (scope : β → Read α) :
    Read (Nat × α × Identities) := do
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
  let mut spans := #[]
  for i in [0:names] do
    let n ← word32
    need ((n == 0) == (i == 0)) "empty identity"
    spans := spans.push ((← get).pos, n)
    skip n
  emptyLists 5 -- theorem parameters, applications, citations, indexed theorems, carriers
  emptyLists 2 -- identity formations and proof bytes
  let profile ← scalars spans -- eight scalar qualification tables
  emptyLists 3 -- quotient representations, operations, adaptations
  tag 0; emptyLists 1 -- no folded target or dependencies
  emptyLists 4 -- scalar applications, ranges, predicates and completions
  return (entry, ← scope profile, spans)

-- The storage reviewer authenticates the entire identity table, including
-- the single Placement<u8> domain name, against the independent project.
-- No qualification edges, establishment, predicate or access policy.
def storageEnvelope (buffer : Bool) (domain : Nat) :
    Read (Nat × ServiceScope × Identities) := do
  let readDomains : Identities → Read Unit := fun names => do
    if buffer then
      need ((← count) == 1) "expected Placement domain"
      let (name,sign,width) ← outputDomain names 1
      need (sign == 2 && width == 8) "wrong Placement carrier"
      let c ← get
      let some (pos,sz) := names[domain]? | throw "missing Placement name"
      need (sz > 0 && name.toUTF8 == c.bytes.extract pos (pos+sz)) "wrong Placement name"
      emptyLists 7
    else emptyLists 8
  envelopeWith readDomains (fun _ => serviceProofScope true)

def envelope : Read (Nat × List Nat) := do
  let (entry, ids, _) ← envelopeWith (fun _ => emptyLists 8) (fun _ => proofScope)
  return (entry, ids)

def serviceEnvelope : Read (Nat × ServiceScope × Identities) :=
  envelopeWith (fun _ => scalarQualifications) (fun _ => consoleProofScope)

def outputEnvelope : Read (Nat × ServiceScope × Identities) :=
  envelopeWith outputQualifications (fun _ => consoleProofScope)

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

private def unsignedScalar (console primitive : Bool) (width : Nat) : Read Bool := do
  match ← byte with
  | 1 => return false -- Boolean
  | 2 =>
    let k ← byte
    let w ← word16
    let extra := (primitive && k == 1 && w == 64) || (k == 2 && (w == 8 || w == 32))
    need ((console && extra) || (k == 1 && w == 32) || ((k == 2 || k == 3) && w == 64))
      "unsupported structural integer"
    return k == 2 && w == width
  | _ => throw "unsupported structural scalar"

-- structural_wire/{structural_type_wire,structural_field_wire}.rs
private def sharedBytes : Read Unit := do tag 1; tag 2 -- borrowed, shared

private def fields (console : Bool) : Read Unit := orderedRows (pure ()) do
  ident; ident
  tag 1 -- relevant
  if ← flag then nonzero -- inline carrier
  match ← byte with
  | 1 => discard (unsignedScalar console false 64)
  | 2 => nonzero
  | 7 => sharedBytes; tag 1 -- ValidUtf8
  | _ => throw "unsupported structural field"

private def cases (console : Bool) : Read Unit := orderedRows ident do ident; fields console

-- terms/{proposition,scalar,integer}.rs. Only the indicated postorder trees
-- are supported. Check all row counts, arities and zero-based child handles.
private def fieldTerm (kind : Nat) (inCase := false) : Read Unit := do
  expect32 1; tag 35 -- integer field in current version
  nonzero
  if inCase then
    expect32 2; tag 3; nonzero
  else expect32 1
  tag 1; nonzero
  intKind kind (if kind == 1 then 32 else 64)

private def unsignedTerm : Read Unit := do
  expect32 1; tag 3; intKind 2 64
  tag 2; discard word64
  need ((← word64) == 0) "literal exceeds u64"

-- Only nonnegative i32 bounds. Signed integer payloads occupy 128 bits.
private def signedBound : Read Unit := do
  expect32 1; tag 3; intKind 1 32
  tag 1
  need ((← word64) < 2147483648 && (← word64) == 0) "unsupported i32 bound"

private def membership : Read Unit := do
  tag 13; nonzero; emptyLists 1; nonzero -- root, path, case

private def clauses (console isSum : Bool) : Read Unit := do
  let n ← count
  need (n > 0) "empty requires wrapper"
  for _ in [0:n] do
    if isSum then
      match ← word32 with
      | 6 =>
        membership
        tag 6; unsignedTerm; fieldTerm 2 true
        tag 6; fieldTerm 2 true; unsignedTerm
        membership
        tag 7; expect32 3; expect32 1; expect32 2; expect32 3 -- conjunction
        tag 10; expect32 2; expect32 0; expect32 4 -- disjunction
      | 7 =>
        need console "unsupported sum clause"
        membership; membership
        tag 6; signedBound; fieldTerm 1 true
        tag 6; fieldTerm 1 true; signedBound
        membership
        tag 7; expect32 3; expect32 2; expect32 3; expect32 4
        tag 10; expect32 3; expect32 0; expect32 1; expect32 5
      | _ => throw "unsupported sum clause"
    else
      expect32 1
      match ← byte with
      | 2 => pure () -- Falsehood
      | 6 => fieldTerm 2; unsignedTerm -- field ≤ literal
      | _ => throw "unsupported record clause"

-- Retain only earlier declarations eligible for a shared array reference.
-- The element, the literal extent and both names must agree. A constrained
-- array can have the same physical element ID as an ordinary array.
private def hasTypeName (spans : Identities) (name : Nat) (expected : String) : Read Bool := do
  let some (pos,n) := spans[name]? | return false
  let bytes := expected.toUTF8
  return n == bytes.size && (← get).bytes.extract pos (pos+n) == bytes

private def arrayName (width n : Nat) := s!"array(named(name(u{width})),literal({n}))"

private def typeRows (console : Bool) (spans : Identities) (width : Nat := 64) : Read (Array Nat) := do
  let mut last := 0
  let mut elements : Array Nat := #[]
  let mut arrays : Array (Nat × Nat) := #[]
  for _ in [0:(← count)] do
    tag 0 -- no quotient carrier
    let id ← word64
    need (last < id) "zero or unordered declaration ID"
    last := id
    let name ← scopeName
    let decl ← scopeName
    let linear ← flag
    tag (if linear then 0 else 1) -- no-code cleanup
    tag (if linear then 0 else 1) -- descriptor cleanup
    tag 0 -- no erased lifetimes
    let mult ← byte
    need (if linear then mult == 3 else mult == 1 || mult == 2) "unsupported multiplicity"
    tag 0 -- no nominal cleanup
    let plain := console && !spans.isEmpty && decl == 0 && mult == 1
    match ← byte with
    | 1 => fields console -- packed
    | 2 =>
      let elem ← word64
      need (elem != 0) "zero array element ID"
      tag 0 -- literal extent
      let n ← word64
      if plain && n > 0 && elements.binSearchContains elem (· < ·) then
        if ← hasTypeName spans name (arrayName width n) then arrays := arrays.push (id,n)
    | 3 => cases console
    | 4 =>
      tag 1 -- borrowed byte sequence
      let access ← byte
      need (access == 2 || (console && (access == 0 || access == 3))) "unsupported byte view access"
    | 6 =>
      let matchesWidth ← unsignedScalar console true width
      if decl == 0 && mult == 1 && matchesWidth then
        if ← hasTypeName spans name s!"named(name(u{width}))" then elements := elements.push id
    | 7 =>
      need plain "unsupported structural reference"
      let target ← word64
      tag 2 -- SharedBorrow only
      let some (_,n) := arrays.binSearch (target,0) (fun a b => a.1 < b.1)
        | throw "undeclared or unsupported array referent"
      need (← hasTypeName spans name s!"ref({arrayName width n})") "wrong array reference name"
    | 17 => tag 1; fields console; clauses console false
    | 18 => cases console; clauses console true
    | _ => throw "unsupported structural type"
  return elements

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

private def domainFields (console : Bool) (expected : Option (Nat × Nat) := none) : Read Unit := do
  let semantic ← word64
  need (semantic != 0) "zero semantic domain"
  tag 1; emptyLists 1 -- explicit empty required memberships
  tag 1 -- complete predicate theory
  ident; nonzero; ident -- identity, carrier, subject identity
  tag 1; nonzero; expect32 1 -- predicate subject and one proposition row
  let predicate ← byte
  if let some key := expected then
    need (key == (semantic,predicate)) "unexpected platform domain"
  match predicate with
  | 1 => need console "unsupported truth predicate"; tag 0; tag 0 -- Truth, no byte predicate or projection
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

-- structural_result_wire.rs. The qualification key is ordered by machine,
-- edge and argument ordinal, with no establishment routes in this profile.
private def qualificationChanges (console : Bool) : Read Unit := do
  let n ← count
  need (console || n ≤ 1) "unsupported qualification changes"
  let mut last := (0, 0, 0)
  for _ in [0:n] do
    let machine ← word64
    let edge ← word64
    let arg ← word32
    need (machine != 0 && edge != 0) "empty qualification identity"
    let (m, e, a) := last
    need (m < machine || (m == machine && (e < edge || (e == edge && a < arg))))
      "unordered qualification changes"
    last := (machine, edge, arg)
    nonzero; nonzero; emptyLists 1 -- source, destination, no establishments

-- Every parent must have been declared earlier. In particular, the
-- supported service graph has no cycles, and concrete roots are declared.
private def serviceIds (declared : Array Nat) : Read (List Nat) := do
  let mut ids := #[]
  let mut last := 0
  for _ in [0:(← count)] do
    let id ← word64
    need (last < id && declared.binSearchContains id (· < ·)) "bad service reference"
    ids := ids.push id
    last := id
  return ids.toList

private def services : Read (List (Nat × Nat × List Nat) × List Nat) := do
  let mut declared := #[]
  let mut rows := #[]
  let mut last := 0
  for _ in [0:(← count)] do
    let id ← word64
    need (last < id) "zero or unordered service ID"
    let name ← word32
    need (0 < name && name < (← get).names) "unknown service name"
    let parents ← serviceIds declared
    rows := rows.push (id, name, parents)
    declared := declared.push id
    last := id
  let roots ← serviceIds declared
  emptyLists 1 -- no installation dependencies
  emptyLists 4 -- view and lifecycle plans, view inputs and restored call uses
  return (rows.toList, roots)

-- module_wire/module_wire.rs, structural_types through reborrow_restored_call_uses.
-- Leave boundary_machines (including its u32 count) to the next reader.
private def serviceTables (console : Bool) (referenceNames : Identities) (width : Nat) :
    Read (List (Nat × Nat × List Nat) × List Nat) := do
  discard (typeRows console referenceNames width)
  emptyLists 1 -- structural referents
  orderedRows (pure ()) (domainFields console)
  qualificationChanges console
  services

def structuralWithServices (console : Bool) (referenceNames : Identities := #[]) :=
  serviceTables console referenceNames 64

-- The argument reader borrows a byte array. Do not admit a byte array
-- reference through the existing console or exit catalog.
def argumentServices (spans : Identities) := serviceTables true spans 8

def structural : Read Unit := discard (structuralWithServices false)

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

-- Separated public and primitive records in larger boundary tables use
-- the same checked headers and completion signatures.
def publicExit : Read Nat := do
  let id ← header
  tag 0
  signature 1
  return id

def primitiveExit (entry publicId : Nat) : Read Declarations := do
  let primitive ← header
  need (publicId < primitive) "unordered boundary IDs"
  tag 10; tag 0 -- hosted primitive, ProcessExit
  let requirementPos := (← get).pos
  let requirement ← word64
  need (requirement == publicId) "wrong public exit requirement"
  signature 0
  return ⟨entry,publicId,primitive,requirement,requirementPos⟩

-- This first profile has exactly a public provider and a sealed process
-- exit primitive. Parse each entire record to locate its successor.
private def boundaries (entry : Nat) : Read Declarations := do
  primitiveExit entry (← publicExit)

-- Keep an unsupported or truncated prefix distinct from an observed zero
-- count. The entry and count position come from this same traversal.
inductive Catalog where
  | empty (entry countPos : Nat)
  | exits (d : Declarations)
  deriving Repr, DecidableEq

def Catalog.expected : Catalog → List Nat
  | .empty .. => []
  | .exits d => [d.publicId, d.primitive]

-- Select exactly once at the domain count. The original catalog has
-- eight empty scalar tables. The additional profile has one Wrapping u64
-- domain with no authority, a singleton set and only vacuous completions.
private def catalogScalars (names : Identities) : Read (Option Nat) := do
  match ← count with
  | 0 => emptyLists 7; return none
  | 1 =>
    need ((← word64) == 1 && (← word64) == 3) "wrong Wrapping domain IDs"
    tag 1; emptyLists 1
    let name ← scopeName
    need (← hasTypeName names name (scalarName "Wrapping" "u64")) "wrong Wrapping identity"
    tag 2; intKind 2 64
    tag 0; tag 0; tag 0 -- no predicate, establishment routes or access policy
    qualificationBody [1] true
    return some name
  | _ => throw "unsupported catalog domains"

private def catalogScope (name : Option Nat) : Read (Option (Nat × Nat) × ScopePlan) := do
  if name.isNone then return (none, ← localScope)
  let n ← count
  need (n > 0) "missing Wrapping entry"
  let mut headers := #[]
  for _ in [0:n] do
    let decl ← scopeDeclaration
    need (!decl.mayBlock) "blocking Wrapping machine"
    headers := headers.push decl.fields.callable
  expect32 n
  for (callable,i) in headers.toList.zipIdx do
    discard (scopeHeader (some (i+1, callable, false)) true)
  let plan ← scopePlan
  let locals := (List.range' 1 n).map fun id => (id,1,id)
  need (plan.callables == locals && plan.candidates.isEmpty) "expected only local machines"
  return (name.map (fun id => (id,n)), plan)

def catalogPlan : Read ScopePlan := do
  let (_, (_,plan), _) ← envelopeWith catalogScalars catalogScope
  return plan

private def wrappingServices (spans : Identities) (name : Nat) : Read Unit := do
  let words ← typeRows false spans -- original shapes only
  emptyLists 1 -- no detached referents
  expect32 3
  for id in [1,2] do
    need ((← word64) == id) "wrong structural domain"
    domainFields false (some (id, if id == 1 then 4 else 16))
  -- The third structural declaration must be the very same domain.
  need ((← word64) == 3 && (← word64) == 3) "wrong structural Wrapping IDs"
  tag 1; emptyLists 1; tag 1
  expect32 name
  need (words.contains (← word64)) "missing u64 carrier"
  need (← hasTypeName spans (← scopeName) "named(name(u64))") "wrong Wrapping subject"
  tag 1; need ((← word64) == 1) "wrong predicate subject"
  expect32 1; tag 1 -- Truth
  tag 0; tag 0; tag 0; tag 0 -- no byte predicate, projection, routes or policy
  qualificationChanges false
  let (rows, roots) ← services
  let expected := ["ProgramStorageEntry", "targets::linux_x86_64::LinuxX86_64PhysicalEntry",
    "targets::linux_x86_64::LinuxX86_64Application"]
  need (rows.length == expected.length && roots.isEmpty) "expected no service roots"
  for ((id,i,parents), (service,j)) in rows.zip expected.zipIdx do
    let owner := scalarEscape s!"nominal(toolchain-owner,path({service}))"
    let identity := s!"trait-application(declaration({owner}),arguments(),lifetimes())"
    need (id == j+1 && parents == (if j == 2 then [1,2] else []) &&
          (← hasTypeName spans i identity)) "wrong platform service"

-- Read both lists from one cursor. Even if the physical count is
-- cleared, earlier references to boundary callables must not disappear.
def classifiedWithNames : Read (Identities × Option Nat × List Nat × Catalog) := do
  let (entry, (wrapping,plan), spans) ← envelopeWith catalogScalars catalogScope
  let ids := plan.boundaries
  match wrapping with
  | none => structural
  | some (name,_) =>
    need (entry == 1) "wrong Wrapping entry"
    wrappingServices spans name
  let pos := (← get).pos
  match ← word32 with
  | 0 =>
    emptyLists 1 -- the no-boundary subset also has no calling signatures
    return (spans,wrapping.map Prod.snd,ids,.empty entry pos)
  | 2 =>
    need wrapping.isNone "Wrapping cannot admit a service"
    return (spans,none,ids,.exits (← boundaries entry))
  | _ => throw s!"unsupported boundary count at {pos}"

private def classified : Read (Option Nat × List Nat × Catalog) := Prod.snd <$> classifiedWithNames

def observe : Read (List Nat × Catalog) :=
  Prod.snd <$> classified

def reconcile (reading : List Nat × Catalog) : Option Catalog :=
  if reading.1 = reading.2.expected then some reading.2 else none

def catalog? (bytes : ByteArray) : Option Catalog :=
  match observe.run ⟨bytes,0,bytes.size,0⟩ with
  | .error _ => none
  | .ok (reading, _) => reconcile reading

-- Carry the separately decoded proof-scope machine count to the
-- cross-check with the published directory and installed control.
def wrappingCatalog? (bytes : ByteArray) : Option (Nat × Nat × Nat) :=
  match classified.run ⟨bytes,0,bytes.size,0⟩ with
  | .ok ((some n,[],.empty entry pos),_) => some (entry,pos,n)
  | _ => none

theorem wrapping_sound {bytes : ByteArray} {entry pos n : Nat}
    (h : wrappingCatalog? bytes = some (entry,pos,n)) :
    catalog? bytes = some (.empty entry pos) := by
  unfold wrappingCatalog? at h
  split at h
  next _ _ _ _ read =>
    cases Option.some.inj h
    unfold catalog? observe
    rw [StateT.run_map, read]
    rfl
  · contradiction

#print axioms wrapping_sound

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
