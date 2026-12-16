import PsiControl
import PsiSiteTerms

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

private def controlId : Read Nat := do
  let id ← word64
  need (id != 0) "zero control ID"
  return id

-- structural_place_wire.rs. In the CLI only, DiscardResidual also names
-- a local place and carries a projection and type. Never accept an
-- InvokeOwned cleanup as a local disposal.
private def localCleanup (cli : Bool) : Read Unit := table do
  match ← byte with
  | 1 | 4 => nonzero -- DiscardRoot, RetireHome
  | 2 => need cli "residual outside CLI"; nonzero; path; nonzero
  | t => throw s!"unsupported cleanup {t} at {(← get).pos - 1}"

-- Jump and both Conditional successors use the same edge layout.
private def successor (cli : Bool) : Read (Nat × Nat) := do
  let edge ← controlId
  let target ← controlId
  ids
  emptyLists 2 -- no erased scalar or proof arguments
  arguments
  localCleanup cli
  return (edge,target)

private def caseArm (cli : Bool) : Read (Nat × Nat) := do
  let edge ← controlId
  let target ← controlId
  nonzero -- case
  ids -- payload fields
  arguments
  localCleanup cli
  return (edge,target)

-- block_wire/terminator_wire.rs and codec/synchronization.rs.
-- The invocation table uses the external completion edge as its site.
-- No other terminator in this profile invokes a machine or boundary.
def terminatorFor (cli : Bool) : Read (Nat × Control.Site) := do
  match ← byte with
  | 2 => -- Return
    nonzero
    nonzero
    localCleanup cli
    return (0,.ret)
  | 4 => -- Crash predicates are propositions, never executable handlers.
    nonzero
    let cause ← byte
    need (cause == 1 || cause == 2) "unknown crash cause"
    table siteProposition
    ids
    return (0,.abort)
  | 13 => -- ReturnUnit
    nonzero
    localCleanup cli
    return (0,.retUnit)
  | 14 => -- Jump
    let (edge,target) ← successor cli
    return (0,.jump edge target)
  | 15 => -- Conditional
    nonzero -- condition
    let (yesEdge,yesTarget) ← successor cli
    let (noEdge,noTarget) ← successor cli
    return (0,.branch yesEdge yesTarget noEdge noTarget)
  | 16 => -- StructuralCase
    nonzero -- source
    path
    let n ← count
    need (n > 0) "empty structural case"
    let mut arms := []
    for _ in [0:n] do arms := (← caseArm cli) :: arms
    return (0,.cases arms.reverse)
  | 17 => -- ExternalCompletion
    let edge ← controlId
    let boundary ← controlId
    tag 1 -- ProcessExit
    ids
    arguments
    ids -- requirement obligations
    ids -- frontier lower bound
    return (edge,.slot boundary true)
  | 18 => -- ReturnStructural
    nonzero
    nonzero
    table do nonzero; path -- returned claims
    localCleanup cli
    return (0,.ret)
  | t => throw s!"unsupported terminator {t} at {(← get).pos - 1}"

def terminator := terminatorFor false

end Omega.Synchronization.Compiler.SiteWire
