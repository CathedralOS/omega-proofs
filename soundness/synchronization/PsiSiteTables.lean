import PsiSiteContract
import PsiSiteTerms

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- provider_candidate_wire.rs. These are candidate declarations in the
-- module. Decoding one does not select a provider or authorize a service.
private def candidate : Read Unit := do
  nonzero -- boundary
  for _ in [0:4] do ident
  emptyLists 1 -- receiving regions
  for _ in [0:4] do ident
  if ← flag then digest
  nonzero -- machine
  table do -- signature parameters
    discard word32; nonzero; multiplicity; access
    emptyLists 2 -- qualifications and projected qualifications
  table do discard word32; discard word32 -- positional refinement
  emptyLists 1 -- required domains
  ids -- service ceiling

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

private def scalarPredicate : Read Unit := do
  let declaration ← word32
  need (declaration > 0 && declaration < (← get).names) "unsupported predicate declaration"
  table valueDecl
  siteProposition

-- module_wire/module_wire.rs, external_providers through
-- declaration_contracts. Stop immediately before the machine count.
def machineTables : Read Unit := do
  emptyLists 1 -- external providers
  table candidate
  emptyLists 3 -- instance requirements, callable contracts and descriptors
  table do tag 1; callableEnvelope -- named machines
  table do tag 1; callableEnvelope -- boundaries
  table callableEnvelope -- declarations
  emptyLists 3 -- float projections, float equalities and proposition declarations
  table scalarPredicate
  emptyLists 5 -- proposition applications, evidence, lanes, output calls and recursion
  table conformance
  emptyLists 3 -- suspension count, sites and plans
  table do -- scalar block invariants
    nonzero; nonzero
    siteProposition
    table do nonzero; nonzero -- incoming edge and obligation
  emptyLists 1 -- operation crash contracts
  table (discard machineContract)

end Omega.Synchronization.Compiler.SiteWire
