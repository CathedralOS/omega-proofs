import PsiSiteFields

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- declaration-encoding/src/terms/table.rs. Row handles are zero based.
-- The children of a node consume the most recent unconsumed roots in
-- their original order. A term must finish with exactly one root.
private def postorder (arity : Read Nat) : Read Unit := do
  let mut roots : Array Nat := #[]
  for index in [0:(← count)] do
    let n ← arity
    need (n ≤ roots.size) "missing term operands"
    let start := roots.size - n
    for i in [start:roots.size] do
      need (some (← word32) == roots[i]?) "noncanonical term handle"
    for _ in [0:n] do roots := roots.pop
    roots := roots.push index
  need (roots.size == 1) "expected exactly one term root"

-- terms/scalar.rs. Check the wire grammar used by the selected contracts
-- and block invariants. The truth of these predicates is a separate check.
def siteScalarTerm : Read Unit := postorder do
  match ← byte with
  | 1 => nonzero; scalarType
  | 2 => discard flag
  | 3 =>
    integerType
    let sign ← byte
    need (sign == 1 || sign == 2) "unknown integer literal"
    skip 16
  -- Wrapping and saturating add, subtract and multiply all carry one
  -- integer type and exactly two children in the scalar term table.
  | 4 | 5 | 6 | 7 | 8 | 9 => integerType; return 2
  | 10 => return 1 -- Boolean negation
  | 11 => return 2 -- Boolean equality
  | 12 | 13 | 14 => integerType; return 2 -- integer comparisons
  | 15 | 16 | 17 => integerType; return 2 -- and, or, xor
  | 18 | 19 => integerType; integerType; return 2 -- wrapping shifts
  | 20 => integerType; return 1 -- bitwise complement
  | 25 | 26 | 27 => integerType; return 2 -- exact add, subtract and multiply
  | 35 | 36 => nonzero; fieldPath; integerType -- field or view extent
  | 39 =>
    need ([1,2,4,8].contains (← byte)) "unknown byte predicate"
    nonzero; fieldPath
  | _ => throw s!"unsupported scalar term at {(← get).pos-1}"
  return 0

private def integerTerm : Read Unit := postorder do
  match ← byte with
  | 1 => discard flag; skip 16
  | 2 => integerType; nonzero
  | 3 => return 2 -- sum
  | 7 => siteScalarTerm -- embedded scalar expression
  | _ => throw s!"unsupported mathematical integer term at {(← get).pos-1}"
  return 0

def propositionFor (storage : Bool) : Read Unit := postorder do
  match ← byte with
  | 1 => pure () -- truth
  | 4 | 5 | 6 => siteScalarTerm; siteScalarTerm
  | 7 => return ← count -- conjunction
  | 10 => need storage "unexpected disjunction"; return ← count
  | 16 => integerTerm; integerTerm -- mathematical integer inequality
  | _ => throw s!"unsupported proposition at {(← get).pos-1}"
  return 0

def siteProposition := propositionFor false

end Omega.Synchronization.Compiler.SiteWire
