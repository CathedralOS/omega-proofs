import PsiSiteTerminator
import PsiSiteOp

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- Machine IDs, place IDs and operation IDs occupy eight bytes. Positions,
-- ordinals and optional reach bindings use four. Never infer an operation
-- ID from its position in the current block.
private def placeDecl : Read Unit := do
  nonzero
  match ← byte with
  | 1 => discard word32
  | 2 => pure ()
  | 3 | 4 => discard word32; nonzero
  | 5 => nonzero; nonzero; nonzero
  | 6 => nonzero; nonzero
  | 7 => discard word32; nonzero; nonzero; discard word64
  | 8 => nonzero; discard word32
  | _ => throw s!"unknown place at {(← get).pos - 1}"

private def callFormation : Read Unit := do
  discard flag -- operation or edge
  nonzero
  discard flag -- authored or compiler generated
  need ((← byte) ≤ 2) "invalid suspension modality"
  need ((← byte) ≤ 2) "invalid blocking modality"
  discard flag
  if ← flag then nonzero

private def rankTuple : Read Nat := do
  let n ← count
  need (n > 0) "empty rank tuple"
  for _ in [0:n] do integerType; nonzero
  return n

-- Only frame the natural ranking. No termination premise enters the
-- synchronization proof and a rank cannot suppress a control edge.
private def ranking : Read Unit := do
  match ← byte with
  | 0 => pure ()
  | 3 =>
    let n ← count
    need (n > 0) "empty ranking"
    for _ in [0:n] do
      let blocks ← count
      need (blocks > 0) "missing ranked blocks"
      nonzero
      let width ← rankTuple
      for _ in [1:blocks] do
        nonzero
        need ((← rankTuple) == width) "inconsistent rank width"
      table do
        nonzero; nonzero; nonzero
        need ((← rankTuple) == width) "wrong rank transfer width"
        let comparison ← byte
        need (comparison == 1 || comparison == 2) "unknown rank comparison"
  | _ => throw "unsupported ranked component"

-- Machine metadata supplies no authority for dropping any instruction.
-- Reject unknown rank forms, content rewrites and assembly requirements.
def machineHeader (expected : Nat) : Read (Nat × Nat) := do
  need ((← word64) == expected) "wrong body ID"
  tag 0 -- any target
  if ← flag then nonzero -- optional attachment
  ranking
  table placeDecl
  table do nonzero; nonzero; path -- block entry claims
  table callFormation
  table do
    nonzero; nonzero; path; multiplicity
    table do nonzero; path
  emptyLists 2 -- identity reshuffles and partition compositions
  let entry ← word64
  let blocks ← count
  need (entry > 0 && blocks > 0) "empty machine"
  return (entry,blocks)

def blockHeader : Read (Nat × Nat) := do
  let block ← word64
  need (block > 0) "zero block"
  table valueDecl
  table valueDecl
  emptyLists 1 -- erased proof formals
  table structuralParameter
  return (block, ← count)

def operationHeader : Read Nat := do
  let id ← word64
  need (id > 0) "zero operation"
  if ← flag then discard word32
  if ← flag then nonzero
  match ← byte with
  | 0 => pure ()
  | 1 => valueDecl
  | 2 => structuralResult
  | _ => throw s!"invalid result at {(← get).pos - 1}"
  return id

-- A call and an external completion use disjoint namespaces even if
-- their operation and edge numbers coincide.
structure Invocation where
  block : Nat
  site : Nat
  action : Control.Site
  deriving DecidableEq

private def blockWith (readOp : Read Control.Site) (cli : Bool) : Read (Control.BlockData × List Invocation) := do
  let (blockId,n) ← blockHeader
  let mut sites := []
  let mut calls := []
  for _ in [0:n] do
    let id ← operationHeader
    let site ← readOp
    tag 0 -- no suspension crossing
    match site with
    | .call _ | .slot _ _ => calls := ⟨blockId,id,site⟩ :: calls
    | _ => pure ()
    sites := site :: sites
  let (edge,term) ← terminatorFor cli
  tag 0 -- no assembly exit
  match term with
  | .slot _ _ | .abort => calls := ⟨blockId,edge,term⟩ :: calls
  | _ => pure ()
  return (⟨blockId, (term :: sites).reverse⟩, calls.reverse)

def machineWith (readOp : Read Control.Site) (cli : Bool) (storage : Bool) (id : Nat) : Read (Control.Description × List Invocation) := do
  let (entry,n) ← machineHeader id
  let mut blocks := []
  let mut calls := []
  for _ in [0:n] do
    let (body,invocations) ← blockWith readOp cli
    blocks := body :: blocks
    calls := invocations :: calls
  let mayBlock ← contractWith cli storage
  return (⟨id,entry,mayBlock,blocks.reverse⟩, calls.reverse.flatten)

def machineFor := machineWith operationKind false

def machine := machineFor false

end Omega.Synchronization.Compiler.SiteWire
