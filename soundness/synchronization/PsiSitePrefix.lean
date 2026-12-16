import PsiCallGraph
import Std.Data.HashSet

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- module_wire/calls/calling_signature_wire.rs. Admit resolved applications,
-- simple ABI storage and runtime formals without generic or callback binders.
def callingSignatures : Read Unit := table do
  nonzero; tag 1; nonzero -- boundary, successful application

private def callingAbi : Read Unit := do
  nonzero; ident; ident
  emptyLists 2 -- static operands, generic formals
  discard flag -- default eligibility
  tag 1; tag 0 -- resolved boundary trait
  tag 1 -- resolved storage
  let n ← count
  for _ in [0:n] do
    nonzero
    if ← flag then nonzero -- callback backing
    let access ← byte
    need (1 ≤ access && access ≤ 4) "unknown structural access"
  if ← flag then nonzero -- result
  need ((← count) == n) "incomplete ABI parameter list"
  for i in [0:n] do
    nonzero
    need ((← word32) == i) "unexpected native parameter ordinal"
  emptyLists 2 -- binders and direct callbacks

private def serviceText : Read String := do
  let n ← word32
  need (n ≤ 1048576) "oversize service text"
  let c ← get
  skip n
  let some s := String.fromUTF8? (c.bytes.extract c.pos (c.pos+n)) | throw "invalid service text"
  return s

private def callingPolicy : Read Unit := do
  tag 1; ident; discard serviceText
  tag 1
  table do
    ident
    tag 1; discard word32 -- proof declaration
    tag 1; tag 1; nonzero -- resolved machine policy
    tag 1; table nonzero -- signatures

-- service_schema_wire.rs. Provider identities index each surface's own
-- ordered UTF-8 table, distinct from the module identity table.
private def packageKey : Read ByteArray := do
  let c ← get
  digest
  let key := c.bytes.extract c.pos (c.pos+32)
  need (key.data.any (· != 0)) "empty service package"
  return key

private def optionalPackage : Read Unit := do
  if ← flag then discard packageKey

private def providerId (n : Nat) : Read Unit := do
  let id ← word32
  need (0 < id && id ≤ n) "unknown service identity"

private def serviceMethod (n : Nat) : Read Unit := do
  discard flag -- completion (return or process exit)
  discard serviceText; discard serviceText; optionalPackage
  providerId n
  let arity ← word32
  need ((← count) == arity) "service parameter arity"
  for _ in [0:arity] do providerId n
  digest
  emptyLists 1 -- entry claims
  if ← flag then providerId n else need ((← word32) == 0) "spurious result identity"
  emptyLists 2 -- result claims and domain memberships
  table (discard serviceText) -- service reach
  emptyLists 1 -- synchronous invocations
  tag 0; discard flag -- no suspension, declared blocking
  discard word64; discard flag -- stack budget and termination flag
  emptyLists 1 -- termination premises

private def serviceSchema : Read Unit := do
  ident; ident -- declaration and application
  let traitId ← word32
  let n ← count
  need (0 < traitId && traitId ≤ n) "unknown service trait"
  let mut seen : Std.HashSet String := {}
  for _ in [0:n] do
    let text ← serviceText
    need (!seen.contains text) "duplicate service identity"
    seen := seen.insert text
  optionalPackage
  table do
    providerId n; providerId n; optionalPackage
    for _ in [0:3] do table (providerId n) -- arguments, lifetimes, requirements
  table (serviceMethod n)

private def entryContract : Read Unit := do
  discard serviceText; nonzero; ident; ident; digest

-- Keep identities and both custody fields from the declaration reader's
-- own cursor. The wire does not give names by their text in these tables.
def providerName (spans : Identities) : Read String := do
  ServiceWire.nameAt spans (← word32)

private def selection (spans : Identities) : Read ServiceWire.Selection := do
  let target ← serviceText
  tag 1 -- fused composition
  let schema ← providerName spans
  let application ← providerName spans
  let declaration ← providerName spans
  let provider ← providerName spans
  let specialization ← if ← flag then some <$> providerName spans else pure none
  tag 1
  let key ← packageKey
  tag 1; tag 1 -- package custody with a present package
  let custodian ← packageKey
  need (custodian == key) "provider and custody package differ"
  return ⟨target,schema,application,declaration,provider,specialization,
    ServiceWire.keyHex key,ServiceWire.keyHex custodian⟩

-- Same ABI, service and custody reader after any checked boundary catalog.
def selectionRows (spans : Identities) : Read (List ServiceWire.Selection) := do
  let mut selected := []
  for _ in [0:(← count)] do selected := (← selection spans) :: selected
  emptyLists 2 -- provider exports, opaque representations
  return selected.reverse

def selections (spans : Identities) : Read (List ServiceWire.Selection) := do
  table callingAbi
  table callingPolicy
  table serviceSchema
  table entryContract
  selectionRows spans

-- Read from byte zero up to the unoptimized behavior table. The empty
-- catalog already consumed the empty calling-signature count.
def prefixTables (kind : CallGraph.Profile) :
    Read (Identities × Bool × List ServiceWire.Selection) := do
  need ((← get).pos == 0) "expected publication start"
  let (spans,exitCatalog) ← match kind with
  | none => do
    let (names,_,observed) ← classifiedWithNames
    let some catalog := reconcile observed | throw "inconsistent boundary references"
    match catalog with
    | .empty .. => pure (names,false)
    | .exits _ => do
      callingSignatures
      pure (names,true)
  | some profile => do
    let (service,names) ← ServiceWire.observeWithNames profile
    need (decide (ServiceWire.Fits profile service)) "inconsistent service declarations"
    callingSignatures
    pure (names,false)
  return (spans,exitCatalog,← selections spans)

end Omega.Synchronization.Compiler.SiteWire
