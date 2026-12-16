import PsiControl
import PsiAtomicPolicy
import PsiSiteFields
import PsiSiteContract

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- OperationKindField in block_wire/block_wire.rs. This reader checks
-- the payload framing needed to locate the next site. Operand typing
-- and discharge of proof obligations still belong to the module checker.
private def projectedPath : Read Unit := do
  let start := (← get).pos
  path
  need ((← get).pos > start + 4) "empty projected path"

private def rangeObligation : Read Unit := do
  if ← flag then nonzero

private def recordFields : Read Unit := table do
  nonzero -- field
  match ← byte with
  | 1 => nonzero; rangeObligation
  | 2 => argument
  | 3 => pure () -- uninitialized
  | 4 => nonzero -- pending scalar
  | _ => throw "unknown record field value"

private def byteOperand : Read Unit := do
  let kind ← byte
  need (kind == 1 || kind == 2) "unknown byte sequence operand"
  argument
  if kind == 1 then nonzero -- field
  nonzero -- length

private def viewRegion : Read Unit := do
  match ← byte with
  | 0 => pure ()
  | 1 => nonzero; nonzero; nonzero
  | 2 => nonzero; nonzero
  | _ => throw "unknown element view region"

private def viewRead (projected : Bool) : Read Unit := do
  -- Zero denotes a single projected descriptor with shared access.
  if (← word64) == 0 then
    need ((← count) == 1) "wrong descriptor count"
    nonzero; tag 2; projectedPath
  nonzero; nonzero; nonzero
  if projected then projectedPath

private def referenceView : Read Unit := do
  argument
  nonzero -- offset
  match ← byte with
  | 0 => pure ()
  | 1 => scalarType
  | 2 => nonzero; nonzero
  | _ => throw "unknown storage view"

private def trappingInteger : Read Unit := do
  let op ← byte
  need (1 ≤ op && op ≤ 8) "unknown trapping integer operation"
  nonzero
  if op != 8 then nonzero -- conversion has one operand

-- A local site must have an explicitly supported payload. The numbers
-- below are wire tags, distinct from synchronization report tags.
private def localPayload (kind : Nat) : Read Unit := do
  match kind with
  | 1 =>
    let sign ← byte
    need (sign == 1 || sign == 2) "invalid integer constant"
    skip 16
  | 2 => discard flag
  | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 21 =>
    nonzero; nonzero
  | 9 | 19 | 20 => nonzero
  | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 =>
    nonzero; nonzero; nonzero
  | 37 | 62 | 70 | 101 | 132 => nonzero
  | 38 | 47 => nonzero; fieldPath; nonzero
  | 40 => nonzero; blob; ids
  | 42 => nonzero; table do nonzero; nonzero; rangeObligation
  | 43 | 102 => nonzero; nonzero
  | 46 => nonzero; path; nonzero; nonzero
  | 58 => nonzero; path; nonzero; nonzero; nonzero; nonzero
  | 59 | 66 => nonzero; path; nonzero
  | 60 => nonzero; path; nonzero; nonzero; nonzero; nonzero; nonzero
  | 64 => ids
  | 68 => recordFields
  | 69 | 112 | 115 | 124 | 140 | 147 => argument
  | 75 => nonzero; path; nonzero; nonzero; nonzero
  | 77 => nonzero; path; discard word64 -- optional field uses zero as absent
  | 78 | 118 | 157 => nonzero; path; discard word64; argument
  | 79 | 98 => nonzero; argument; nonzero; viewRegion
  | 81 | 92 => viewRead (kind == 92)
  | 83 => nonzero; recordFields
  | 84 => nonzero; path
  | 85 => nonzero; fieldPath
  | 86 => nonzero; path; nonzero; nonzero; nonzero; nonzero
  | 89 | 108 => nonzero; projectedPath
  | 90 => nonzero; projectedPath; nonzero
  | 91 => trappingInteger
  | 94 | 103 => pure ()
  | 95 => byteOperand; byteOperand; nonzero
  | 96 => nonzero; nonzero; nonzero; nonzero
  | 97 => argument; path; nonzero; nonzero; nonzero; nonzero
  | 100 | 106 =>
    nonzero; path; discard word64; nonzero
    if kind == 106 then nonzero
  | 104 =>
    byteOperand
    need ([1,2,4,8].contains (← byte)) "unknown byte sequence predicate"
  | 105 => byteOperand; byteOperand
  | 107 => arguments
  | 111 => referenceView
  | 113 | 114 | 152 => argument; nonzero; nonzero; nonzero; nonzero
  | 116 => nonzero; path; nonzero; nonzero
  | 117 => nonzero; rangeObligation
  | 120 =>
    argument
    if ← flag then nonzero; nonzero; nonzero; nonzero
  | 144 => argument; nonzero; discard word64; nonzero
  | 151 => argument; nonzero; nonzero; nonzero
  | 155 =>
    need ((← byte) ≤ 2) "unknown integer bit operation"
    nonzero
  | _ => throw s!"unsupported Psi operation {kind} at {(← get).pos - 1}"

-- Claim transfers and boundary completion receipts have the same
-- encoding. Each row carries a claim, an argument index and a path.
private def claimRows : Read Unit := table do
  nonzero; discard word32; path

def directCall (kind : Nat) (cli : Bool := false) : Read Control.Site := do
  let callee ← word64
  need (callee > 0) "zero callee"
  if kind != 41 then
    ids
    emptyLists 2 -- erased scalar and proof arguments
  if kind != 33 then
    arguments
    claimRows
  ids -- requirement obligations
  crashRoutesWith cli
  if kind == 41 || kind == 50 then emptyLists 1 -- selected evidence
  return .call callee

-- block_wire/atomic_operations.rs uses event numbers, while the control
-- projection uses Serial.Access.tag. Resident-obligation accesses and
-- fences are outside this reader. The six ordinary events use the same
-- memory-order policy as the independent serial admission check.
private def memoryOrder : Read AtomicPolicy.Order := do
  match ← byte with
  | 1 => return .relaxed
  | 2 => return .receive
  | 3 => return .publish
  | 4 => return .both
  | 5 => return .global
  | _ => throw "unknown atomic order"

private def atomicEvent : Read Serial.Access := do
  match ← byte with
  | 1 => return .load
  | 2 => nonzero; return .store
  | 3 =>
    let op ← byte
    need (1 ≤ op && op ≤ 5) "unknown atomic update"
    nonzero
    return .modify
  | 4 => nonzero; return .swap
  | 5 => nonzero; nonzero; return .compare
  | 6 =>
    tag 2 -- single attempt
    match ← byte with
    | 1 => tag 2 -- observing
    | 2 => tag 4 -- nonobserving
    | _ => throw "unknown atomic observation"
    nonzero; nonzero
    return .once
  | _ => throw "unknown atomic event"

private def atomicSite : Read Control.Site := do
  nonzero; path
  let event ← atomicEvent
  let order ← memoryOrder
  let failure ← match event with
    | .compare | .once => memoryOrder
    | _ => pure .relaxed
  need (AtomicPolicy.legal event order failure) "illegal atomic order"
  return .access event.tag

def operationKind : Read Control.Site := do
  let kind ← byte
  match kind with
  | 33 | 34 | 39 | 41 | 50 => directCall kind
  | 93 => atomicSite
  | 35 =>
    let boundary ← word64
    need (boundary > 0) "zero call boundary"
    ids; arguments; claimRows; ids
    return .slot boundary false
  | _ =>
    localPayload kind
    return .localOp

end Omega.Synchronization.Compiler.SiteWire
