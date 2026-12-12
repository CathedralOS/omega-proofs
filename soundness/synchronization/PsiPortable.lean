import PsiPortableCalls

namespace Omega.Synchronization.Psi.Portable

/- An executable projection of published Rust PSIART v4, PSITERM 323/143.
   Only the graph below can be executed. This is not a checker of Rust
   publication authority, compiler proofs, or canonical artifact acceptance.
   Field order follows artifact/wire/src/codecs/module_wire/module_wire.rs.
   Every table before and after the machine table is consumed in order. -/

private structure Cursor where
  bytes : ByteArray
  pos : Nat
  limit : Nat
  names : Nat := 0

private abbrev Read := StateT Cursor Option

private def byte : Read Nat := do
  let c ← get
  guard (c.pos < c.limit)
  let some v := c.bytes[c.pos]? | failure
  set { c with pos := c.pos + 1 }
  return v.toNat

private def word16 : Read Nat := do return (← byte) + 256 * (← byte)
private def word32 : Read Nat := do return (← word16) + 65536 * (← word16)
private def word64 : Read Nat := do return (← word32) + 4294967296 * (← word32)
private def tag (v : Nat) : Read Unit := do guard ((← byte) = v)
private def flag : Read Bool := do
  let b ← byte
  guard (b ≤ 1)
  return b == 1

private def magic (s : String) : Read Unit := do
  for v in s.toUTF8.data do tag v.toNat

private def takeBytes (n : Nat) : Read ByteArray := do
  let c ← get
  guard (c.pos + n ≤ c.limit)
  set { c with pos := c.pos + n }
  return c.bytes.extract c.pos (c.pos + n)

private def digest : Read Unit := do discard <| takeBytes 32

private def text : Read String := do
  let n ← word32
  guard (n ≤ 1048576)
  let some s := String.fromUTF8? (← takeBytes n) | failure
  return s

-- Bound every iteration before entering it. Even the smallest variable row
-- takes at least one byte, and this profile caps metadata tables at 4096.
private def count (maximum : Nat := 4096) : Read Nat := do
  let n ← word32
  let c ← get
  guard (n ≤ maximum ∧ c.pos + n ≤ c.limit)
  return n

private def table (row : Read Unit) : Read Unit := do
  for _ in [0:(← count)] do row

private def emptyLists (n : Nat) : Read Unit := do
  for _ in [0:n] do guard ((← word32) = 0)

private def ident : Read Unit := do guard ((← word32) < (← get).names)
private def nonzero : Read Unit := do guard ((← word64) ≠ 0)
private def indexList : Read Unit := table (discard word32)

private def namesTable (moduleNames : Bool) : Read Unit := do
  let n ← count
  if moduleNames then
    guard (n > 0)
    modify fun c => { c with names := n }
  let mut seen : List String := []
  for i in [0:n] do
    let s ← text
    if moduleNames then guard ((s = "") ↔ i = 0)
    guard (s ∉ seen)
    seen := s :: seen

private def packageKey : Read Unit := do
  if ← flag then digest

private def custody : Read Unit := do
  let owner ← byte
  guard (1 ≤ owner ∧ owner ≤ 5)
  if owner = 1 then
    tag 1
    digest

-- callable-encoding/src/machine_declarations.rs. Only non-specialized,
-- non-suspending declarations without crypto rounds or formal parameters.
private def declaration : Read Unit := do
  ident; ident; ident
  emptyLists 1
  ident; ident
  digest
  tag 0; tag 0; tag 0

-- Proof metadata carries variable strings, declaration indices and call
-- summaries. None of these summaries supplies executable call targets.
private def proofScope : Read Unit := do
  table do
    tag 2
    declaration
  table do
    discard word32
    tag 1; ident
    packageKey
    discard flag; discard flag
    emptyLists 1 -- type parameters
    tag 1 -- available compiler evaluation declaration
    discard text; custody
    emptyLists 1 -- services
    tag 0; tag 0 -- suspend, block
    discard flag; discard flag -- terminates, entry requires
    tag 0 -- no linear carrier
    if ← flag then discard text -- invocation refusal
    tag 1; emptyLists 1 -- no authority requests
    if ← flag then emptyLists 1 else discard text -- synchronous targets or error
  table do
    discard word32
    let kind ← byte
    guard (kind = 1 ∨ kind = 2)
    nonzero
  tag 0; tag 0 -- obligations, unscoped recipe
  table do
    discard word32
    indexList; indexList; indexList -- states, binders, dynamic realizations
    discard flag
  table do
    discard word32
    indexList; indexList -- dependencies, signatures
  indexList; indexList -- declarations, owners
  table do discard word32; discard word32 -- candidate providers
  table do
    discard word32
    table do
      for _ in [0:4] do discard word32 -- binder, callee, state, operator
      emptyLists 1 -- static bindings
    emptyLists 1 -- cleanup
  emptyLists 2 -- checked recursive components, pending evaluation conditions

-- Dormant provider vocabulary. Only ordinary parameterless, normally
-- returning trait requirements. No intrinsic, attached handler or callback.
private def boundary : Read Unit := do
  nonzero
  tag 1; digest; declaration
  emptyLists 1 -- method arguments
  tag 0; tag 0 -- provider execution, no numeric intrinsic
  ident; ident
  tag 0; tag 1; tag 0 -- callable role, trait, normal return
  discard flag
  tag 0 -- attachment
  emptyLists 4 -- parameter order, scalars, crash routes, structural parameters
  tag 0 -- unit result
  emptyLists 1 -- reference regions
  if ← flag then emptyLists 1 -- result lifetimes
  emptyLists 4 -- requirements, normal qualifications, membership pre/post
  emptyLists 3 -- scalar domains, scalar pre/post
  emptyLists 4 -- reference outputs, local roots, content guarantees, fixed services
  tag 0 -- installation-bound reach
  if ← flag then nonzero -- owning service
  emptyLists 2 -- published service ceiling and synchronous entries

private def schema : Read Unit := do
  ident; ident -- declaration and application
  discard word32 -- trait name (service-local index)
  namesTable false
  packageKey
  table do -- receivers
    discard word32; discard word32
    packageKey
    indexList; indexList; indexList -- arguments, lifetimes, requirements
  table do -- methods
    tag 0 -- normal return
    discard text; discard text; packageKey
    discard word32 -- requirement
    emptyLists 2 -- parameter count and types
    digest
    emptyLists 1 -- entry claims
    tag 0; discard word32 -- no result
    emptyLists 4 -- result claims, memberships, service reach, synchronous calls
    tag 0; tag 0 -- may suspend and may block
    discard word64 -- same-stack bytes
    discard flag
    emptyLists 1 -- termination premises

private def providerMetadata : Read Unit := do
  table do -- services
    nonzero; ident
    emptyLists 1 -- parents
  emptyLists 2 -- root services and installation dependencies
  emptyLists 4 -- views, lifecycles, inputs, reborrows
  table boundary
  table do -- calling signatures
    nonzero; tag 1; nonzero
  table do -- ABI declarations
    nonzero; ident; ident
    emptyLists 2 -- operands, formals
    discard flag
    tag 1; tag 0 -- physical owner is a boundary trait
    tag 1 -- storage available
    emptyLists 1; tag 0 -- no parameters or result
    emptyLists 3 -- runtime formals, binders, direct callbacks
  emptyLists 1 -- policy requests
  table schema
  emptyLists 1 -- program entry contracts
  table do -- retained provider selections
    discard text
    let mode ← byte
    guard (mode = 1 ∨ mode = 2)
    ident; ident; ident; ident
    if ← flag then ident
    packageKey; custody
  emptyLists 2 -- provider exports, opaque representations

private def target (machines : Nat) : Read Nat := do
  let t ← word64
  guard (1 ≤ t ∧ t ≤ machines)
  return t

-- Keep a second view of direct calls from the unoptimized behavior table.
-- Refuse disagreement, including deletion of an invocation by optimization.
private def behavior : Read Graph := do
  let n ← count 16
  guard (n > 0)
  let mut rows := []
  for i in [0:n] do
    guard ((← word64) = i+1)
    let mut calls := []
    for j in [0:(← count 2)] do
      tag 0 -- Invocation, never boundary, service, crash or cleanup
      guard ((← word64) = 1) -- block
      tag 0 -- operation site
      guard ((← word64) = j+1)
      calls := (← target n) :: calls
    rows := calls.reverse :: rows
  return rows.reverse

private def envelope : Read Unit := do
  emptyLists 2 -- services, invocations
  tag 0; tag 0 -- no suspension or blocking
  tag 1; emptyLists 1 -- unconditionally terminating

private def catalog (machines : Nat) : Read Unit := do
  emptyLists 1 -- external providers
  table do -- provider candidates
    nonzero -- boundary
    ident; ident; ident; ident
    emptyLists 1 -- receiving region arguments
    ident; ident; ident; ident
    packageKey
    discard <| target machines
    emptyLists 4 -- signature, refinements, domains, service ceiling
  emptyLists 1 -- provider instance requirements
  emptyLists 2 -- dynamic callable contracts and descriptors
  guard ((← word32) = machines)
  for i in [0:machines] do
    tag 1
    guard ((← word64) = i+1)
    envelope
  table do tag 1; nonzero; envelope -- boundary envelopes
  table do nonzero; envelope -- declaration envelopes
  emptyLists 2 -- float projections and equalities
  emptyLists 3 -- propositions, scalar predicates, applications
  emptyLists 4 -- evidence terms, lanes, output calls, recursive components
  emptyLists 1 -- closed conformance applications
  emptyLists 3 -- suspension plan count, sites and plans
  emptyLists 2 -- block invariants and operation crash contracts

-- MachineContract from callable-encoding/src/contracts.rs.
private def contract : Read Unit := do
  nonzero
  tag 1; declaration
  tag 0 -- no selected dispatch
  emptyLists 3 -- parameters, order and structural parameters
  tag 0; tag 0 -- unit, no result lifetimes
  emptyLists 1 -- entry claims
  for _ in [0:3] do -- services, synchronous entries, crash routes
    if ← flag then emptyLists 1
  for _ in [0:2] do -- declared suspension and blocking
    if ← flag then tag 0
  tag 0; tag 0; tag 0 -- no must-suspend, must-block, must-crash
  tag 0; tag 0 -- no published suspension or blocking
  tag 0 -- no closed reach application
  emptyLists 2 -- published service ceiling and synchronous entries
  if ← flag then emptyLists 1 -- writes
  tag 1 -- terminates
  emptyLists 4 -- content claims, crash routes, erased scalars and proofs
  emptyLists 3 -- membership pre/post, termination premises
  emptyLists 4 -- requires, checked requires, ensures and outcome ensures

private def machine (machines id : Nat) : Read (List Nat) := do
  guard ((← word64) = id)
  tag 0; tag 0; tag 0 -- any target, no attachment or ranked SCC
  emptyLists 2 -- places, entry claims
  let n ← count 2
  for j in [0:n] do -- call formations
    tag 0 -- operation, not edge
    guard ((← word64) = j+1)
    discard flag -- authored or compiler-generated
    tag 0; tag 0 -- no acknowledgement of suspension or blocking
    tag 0; tag 0 -- both modalities Never
    discard flag -- syntactic suspension position
    tag 0 -- no tail callee
  emptyLists 3 -- loan completions, reshuffles, compositions
  guard ((← word64) = 1) -- entry block
  guard ((← word32) = 1) -- exactly one block
  guard ((← word64) = 1) -- block ID
  emptyLists 4 -- scalar, erased scalar, erased proof and structural inputs
  guard ((← word32) = n)
  let mut calls := []
  for j in [0:n] do
    guard ((← word64) = j+1)
    tag 0; tag 0 -- no static reach binding or required contract
    tag 0 -- unit operation result
    tag 34 -- CallUnit
    calls := (← target machines) :: calls
    emptyLists 4 -- ordinary, erased scalar, erased proof and structural arguments
    emptyLists 3 -- claim transfers, obligations and crash continuations
    tag 0 -- no suspension crossing
  tag 13 -- ReturnUnit
  guard ((← word64) = 1) -- sole edge
  emptyLists 1 -- cleanup
  tag 0 -- no assembly exit
  contract
  return calls.reverse

private def semantic : Read Graph := do
  magic "PSITERM"; tag 0
  guard ((← word16) = 323)
  guard ((← word16) = 143)
  tag 1; tag 1 -- present, direct machine
  guard ((← word64) = 1)
  namesTable true
  emptyLists 5 -- theorem parameters, applications, citations, indexed roots, carriers
  emptyLists 2 -- identity formations and proof bytes
  emptyLists 8 -- scalar qualifications
  emptyLists 3 -- quotient representations, operations and adaptations
  tag 0; emptyLists 1 -- no folded target or dependencies
  emptyLists 4 -- scalar applications and range, predicate, completion conditions
  proofScope
  emptyLists 4 -- structural types, referents, domains, qualification changes
  providerMetadata
  let reference ← behavior
  catalog reference.length
  table contract -- declaration contracts
  let n ← word32
  guard (n = reference.length)
  let mut rows := []
  for i in [0:n] do rows := (← machine n (i+1)) :: rows
  guard (rows.reverse = reference)
  emptyLists 2 -- target and native layouts
  emptyLists 5 -- boundary demands, callbacks, interrupts, candidates and tasks
  emptyLists 3 -- package schemas, openings and sites
  emptyLists 1 -- assembly disposals
  guard ((← get).pos = (← get).limit)
  return rows.reverse

-- The optimizer's selection vector is independently length-prefixed.
-- Its fingerprints are opaque. No optimization claim establishes safety.
private def optimizationRecord : Read Unit := do
  magic "PSIOEXE"; tag 0
  guard ((← word16) = 2)
  let size ← word64
  let start := (← get).pos
  magic "PSIOPT"; tag 0; tag 0
  guard ((← word32) = 1)
  let n ← count 9
  let mut prev := 0
  for _ in [0:n] do
    let selection ← byte
    guard (prev < selection ∧ selection ≤ 9)
    prev := selection
  guard ((← get).pos = start + size)
  guard ((← word16) = 143)
  let input ← takeBytes 32
  guard ((← word16) = 143)
  let output ← takeBytes 32
  if n = 0 then guard (input == output)
  guard ((← get).pos = (← get).limit)

private def artifactGraph : Read Graph := do
  magic "PSIART"; tag 0; tag 0
  guard ((← word16) = 4)
  let body ← word64
  let optimization ← word64
  tag 0 -- no debug section
  let publication ← word64
  let c ← get
  guard (c.pos + body + optimization + publication = c.limit)
  let bodyEnd := c.pos + body
  set { c with limit := bodyEnd }
  let graph ← semantic
  set { c with pos := bodyEnd, limit := bodyEnd + optimization }
  optimizationRecord
  set { c with pos := bodyEnd + optimization }
  let metadata ← word64
  guard (metadata > 0 ∧ (← get).pos + metadata ≤ c.limit)
  return graph

/-- Extract a one-based unit-call graph. Only the exact semantic section
    contributes instructions. Framed optimization and publication metadata
    have no authority in this interpreter. Publication declarations and
    any following evidence are opaque within their section. -/
def project (artifact : ByteArray) : Option Graph :=
  artifactGraph.run' { bytes := artifact, pos := 0, limit := artifact.size }

end Omega.Synchronization.Psi.Portable
