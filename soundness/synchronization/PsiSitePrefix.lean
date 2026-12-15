import PsiCallGraph
import Std.Data.HashSet

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- module_wire/calls/calling_signature_wire.rs. Admit resolved applications,
-- simple ABI storage and runtime formals without generic or callback binders.
private def callingSignatures : Read Unit := table do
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

private def selection : Read Unit := do
  discard serviceText; tag 1 -- fused composition
  for _ in [0:4] do ident
  if ← flag then ident
  tag 1
  let key ← packageKey
  tag 1; tag 1 -- package custody with a present package
  need ((← packageKey) == key) "provider and custody package differ"

-- Read from byte zero up to the unoptimized behavior table. The empty
-- catalog already consumed the empty calling-signature count. This is
-- framing only. No service selection or declaration grants permission.
def prefixTables (kind : CallGraph.Profile) : Read Unit := do
  need ((← get).pos == 0) "expected publication start"
  match kind with
  | none =>
    let some catalog := reconcile (← ExitWire.observe) | throw "inconsistent boundary references"
    match catalog with
    | .empty .. => pure ()
    | .exits _ => callingSignatures
  | some profile =>
    let service ← ServiceWire.observe profile
    need (decide (ServiceWire.Fits profile service)) "inconsistent service declarations"
    callingSignatures
  table callingAbi
  table callingPolicy
  table serviceSchema
  table entryContract
  table selection
  emptyLists 2 -- provider exports, opaque representations

end Omega.Synchronization.Compiler.SiteWire
