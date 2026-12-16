import PsiSiteTerms

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- callable-encoding/src/machine_declarations.rs. Use the same declaration
-- restrictions as the proof scope (no captures, suspension or crypto).
private def commitment : Read Unit := do
  let c ← get
  digest
  need ((c.bytes.extract c.pos (c.pos+32)).data.any (· != 0)) "empty commitment"

private def checkedDeclaration : Read Bool := do
  ident; ident; ident -- machine, state and semantic declaration
  table ident
  ident; ident -- callable and result
  commitment
  tag 0
  let blocking ← flag
  if ← flag then
    for _ in [0:4] do
      let name ← word32
      need (0 < name && name < (← get).names) "unknown specialization identity"
    commitment
    tag 0 -- no capture
  return blocking

private def dispatch : Read Unit := do
  discard word64
  digest
  for _ in [0:5] do ident
  nonzero

-- declaration-encoding/src/crash_routes.rs. At most one unconditional
-- route per cause, in increasing cause order. Only the CLI allows a
-- single, explicitly decoded predicate guard in place of truth.
def crashRoutesWith (cli : Bool) : Read Unit := do
  let mut prior := 0
  for _ in [0:(← count)] do
    let cause ← byte
    need (prior < cause && cause ≤ 2) "unsupported crash route"
    prior := cause
    need ((← count) == 1) "expected a single crash guard"
    match ← byte with
    | 0 => pure ()
    | 1 => need cli "unexpected crash guard"; propositionWith true true
    | _ => throw "unknown crash guard"

def crashRoutes := crashRoutesWith false

private def functionResult : Read Unit := do
  match ← byte with
  | 0 => pure ()
  | 1 => valueDecl
  | 2 =>
    nonzero; nonzero; multiplicity
    ids; table pathQualification
    emptyLists 1 -- reference sources
  | _ => throw s!"unknown machine result at {(← get).pos-1}"

private def writes : Read Unit := table do discard word32; ids

private def contractText : Read String := do
  let n ← word32
  let c ← get
  skip n
  let some s := String.fromUTF8? (c.bytes.extract c.pos (c.pos+n)) |
    throw "invalid contract text"
  return s

-- Field paths in the storage profile have no effect on control.
private def contentClaim (storage : Bool) : Read Unit := do
  nonzero
  tag 1 -- entry version
  nonzero
  if storage then
    table do tag 1; discard contractText -- field segment
  else emptyLists 1
  table do
    nonzero; discard word64 -- projection domain and report fingerprint
    let algebra ← byte
    need (algebra == 1 || algebra == 2) "unknown content algebra"
    discard contractText

-- callable-encoding/src/reach.rs. Frame only closed specializations
-- without captures. Concrete generic calls still require the independent
-- machine body and call checks, even for a forwarded argument.
private def reachProjection : Read Unit := do
  match ← byte with
  | 0 => discard word32 -- invoked binder
  | 1 =>
    discard word32; discard word32 -- binder, formal
    match ← byte with
    | 0 => pure ()
    | 1 | 2 => discard word32; ids
    | _ => throw s!"unsupported write target at {(← get).pos-1}"
  | _ => throw s!"unknown reach projection at {(← get).pos-1}"

private def reachParameter (kind : Nat) : Read Unit := do
  match kind with
  | 0 | 1 =>
    tag kind
    let text ← contractText
    need (!text.isEmpty && (kind == 0 || text.startsWith "#omega-const:")) "unsupported reach argument"
  | 3 =>
    tag 4 -- machine without an explicit service upper bound
    tag 0 -- no nominal requirement
    emptyLists 2 -- no requirement parameter kinds or arguments
    for _ in [0:2] do -- upper bound, selected effects
      tag 0; tag 0 -- no suspension or blocking
      discard flag; discard flag; discard flag -- trap, abort, termination
    ident; commitment
    emptyLists 1 -- no selected service reach
    if ← flag then writes
    if ← flag then nonzero -- selected callee
    tag 0 -- no schema
  | _ => throw s!"unknown reach parameter at {(← get).pos}"

private def closedReach : Read Unit := do
  ident
  commitment; commitment
  for _ in [0:5] do
    discard flag
    emptyLists 1 -- parameter dependencies
  if ← flag then
    writes
    table reachProjection
  commitment
  let mut kinds := #[]
  for _ in [0:(← count)] do kinds := kinds.push (← byte)
  need ((← count) == kinds.size) "reach telescope has the wrong arity"
  for kind in kinds do reachParameter kind
  tag 0 -- no capture
  ids -- concrete reach
  indexList -- parameter reach
  table do -- applied operation sites without a nested specialization
    tag 0; nonzero
    discard word32 -- binder
    tag 0
  table do -- forwarded calls
    discard flag; nonzero; nonzero -- operation or edge, then callee
    table do discard word32; discard word32 -- binder map

-- callable-encoding/src/contracts.rs. The result is the published flag,
-- independently checked against the inner declaration when present.
def contractHeader : Read Bool := do
  nonzero
  tag 1
  let declared ← checkedDeclaration
  if ← flag then dispatch
  return declared

def contractWith (cli storage : Bool) : Read Bool := do
  let declared ← contractHeader
  table valueDecl
  table (discard flag) -- parameter order
  table structuralParameter
  functionResult
  if ← flag then emptyLists 1 -- result lifetimes
  table do nonzero; nonzero; path -- entry claims
  if ← flag then ids
  if ← flag then ids
  if ← flag then crashRoutesWith cli
  if ← flag then tag 0
  if ← flag then discard flag
  tag 0; tag 0; tag 0 -- no required suspension, blocking or crash
  tag 0 -- no published suspension
  let mayBlock ← flag
  need (declared == mayBlock) "inconsistent blocking flag"
  if ← flag then closedReach
  ids; ids -- published service ceiling and synchronous entries
  if ← flag then writes
  discard flag -- termination
  table (contentClaim storage)
  crashRoutesWith cli
  emptyLists 2 -- erased scalar and proof formals
  if storage then
    -- contracts.rs, structural membership on the current version only.
    for _ in [0:3] do table do tag 2; nonzero; fieldPath; tag 2; nonzero
  else emptyLists 3
  table (propositionWith cli storage)
  table (propositionWith cli storage)
  table do nonzero; propositionWith cli storage
  emptyLists 1 -- outcome specific ensures
  return mayBlock


def contractFor := contractWith false
def machineContract := contractFor false

end Omega.Synchronization.Compiler.SiteWire
