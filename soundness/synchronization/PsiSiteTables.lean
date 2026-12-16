import PsiSiteContract
import PsiSiteTerms
import PsiSitePrefix

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- Keep the candidate row in wire order. Its slot is a boundary ID, not
-- the larger declaration ID stored in the proof scope. An offered method
-- remains subject to the separate installation and live-service checks.
private def candidate (storage : Bool) (spans : Identities) : Read ServiceWire.Candidate := do
  let boundary ← word64
  need (boundary > 0) "missing candidate boundary"
  let requirement ← providerName spans
  let sourceRequirement ← providerName spans
  let application ← providerName spans
  let receiving ← providerName spans
  emptyLists 1 -- receiving regions
  let provider ← providerName spans
  let declaration ← providerName spans
  let callable ← providerName spans
  let sourceCallable ← providerName spans
  let owner ← if ← flag then do
    let c ← get
    digest
    pure (some (ServiceWire.keyHex (c.bytes.extract c.pos (c.pos+32))))
  else pure none
  let machine ← word64
  need (machine > 0) "missing candidate machine"
  let mut parameters := []
  for _ in [0:(← count)] do
    let index ← word32
    let typeId ← word64
    let kind ← byte
    let mode ← byte
    need (typeId > 0 && 1 ≤ kind && kind ≤ 3 && 1 ≤ mode && mode ≤ 4) "invalid candidate parameter"
    if storage then
      ids; table pathQualification
    else emptyLists 2
    parameters := (index,typeId,kind,mode) :: parameters
  let mut refinement := []
  for _ in [0:(← count)] do refinement := (← word32, ← word32) :: refinement
  if storage then
    table do discard word32; qualificationPath; nonzero
  else emptyLists 1
  let mut ceiling := []
  for _ in [0:(← count)] do
    let id ← word64
    need (id > 0) "missing candidate service"
    ceiling := id :: ceiling
  return ⟨boundary,requirement,sourceRequirement,application,receiving,provider,declaration,
    callable,sourceCallable,owner,machine,parameters.reverse,refinement.reverse,ceiling.reverse⟩

-- In the storage profile the caller must also authenticate the full
-- encoded catalog. The returned view omits qualification payloads.
def candidatesFor (storage : Bool) (spans : Identities) : Read (List ServiceWire.Candidate) := do
  emptyLists 1 -- external providers
  let mut rows := []
  for _ in [0:(← count)] do rows := (← candidate storage spans) :: rows
  return rows.reverse

def candidates := candidatesFor false

-- callable-encoding/src/catalogs.rs. No dynamic callable descriptors,
-- invocation parameters, suspension or termination premises.
private def callableEnvelope : Read Unit := do
  nonzero
  ids
  emptyLists 1
  tag 0
  discard flag -- blocking
  if ← flag then emptyLists 1 -- terminates with no premises, or no guarantee

private def targetCallable : Read Unit := do
  let kind ← byte
  need (kind == 1 || kind == 2) "unknown conformance callable"
  nonzero

-- module_wire/proofs/closed_conformance_wire.rs. Only nongeneric
-- schemas. A definition is one length-delimited byte string.
private def conformance : Read Unit := do
  nonzero; ident
  emptyLists 1 -- telescope
  ident
  emptyLists 2 -- trait lifetimes and arguments
  table do
    ident; targetCallable
    match ← byte with
    | 1 => pure () -- unit
    | 2 => scalarType
    | 3 => nonzero
    | _ => throw "unknown callable result"
  table do
    for _ in [0:5] do ident
    blob; tag 1
    emptyLists 2 -- lifetime parameter count and parameter kinds
    tag 0 -- no finite tuples
  table do
    ident; ident; ident
    targetCallable
    if ← flag then digest
    emptyLists 1 -- method arguments
  table do
    ident; ident; ident
    emptyLists 1 -- family tuple
    ident; ident
    if ← flag then ident
  discard word64; digest -- report fingerprint and commitment

private def scalarPredicate (cli : Bool) : Read Unit := do
  let declaration ← word32
  need (declaration > 0 && declaration < (← get).names) "unsupported predicate declaration"
  table valueDecl
  propositionWith cli cli

-- module_wire/module_wire.rs, provider instance requirements through
-- declaration_contracts. Stop immediately before the machine count.
def machineTablesWith (cli storage : Bool) : Read Unit := do
  emptyLists 3 -- instance requirements, callable contracts and descriptors
  table do tag 1; callableEnvelope -- named machines
  table do tag 1; callableEnvelope -- boundaries
  table callableEnvelope -- declarations
  emptyLists 3 -- float projections, float equalities and proposition declarations
  table (scalarPredicate cli)
  emptyLists 5 -- proposition applications, evidence, lanes, output calls and recursion
  table conformance
  emptyLists 3 -- suspension count, sites and plans
  table do -- scalar block invariants
    nonzero; nonzero
    propositionWith cli cli
    table do nonzero; nonzero -- incoming edge and obligation
  emptyLists 1 -- operation crash contracts
  table (discard (contractWith cli storage))

def machineTablesFor := machineTablesWith false

def machineTables := machineTablesFor false

end Omega.Synchronization.Compiler.SiteWire
