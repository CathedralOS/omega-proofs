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
def scalarTermWith (cli : Bool) : Read Unit := postorder do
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
  | 21 | 22 =>
    need cli "unsupported integer conversion"
    integerType; integerType; return 1
  | 25 | 26 | 27 => integerType; return 2 -- exact add, subtract and multiply
  | 34 => need cli "unexpected Boolean field"; nonzero; fieldPath
  | 35 | 36 => nonzero; fieldPath; integerType -- field or view extent
  | 46 =>
    need (cli && [1,2].contains (← byte)) "unexpected floating point bits"
    return 1
  | 39 =>
    need ([1,2,4,8].contains (← byte)) "unknown byte predicate"
    nonzero; fieldPath
  | _ => throw s!"unsupported scalar term at {(← get).pos-1}"
  return 0

def siteScalarTerm := scalarTermWith false

private def integerTerm (cli : Bool) : Read Unit := postorder do
  match ← byte with
  | 1 => discard flag; skip 16
  | 2 => integerType; nonzero
  | 3 => return 2 -- sum
  | 7 => scalarTermWith cli -- embedded scalar expression
  | _ => throw s!"unsupported mathematical integer term at {(← get).pos-1}"
  return 0

-- Tags in the Linux x86-64 CPU feature catalog. A feature test is a
-- scalar observation, never an invocation or an assumption of truth.
def x86Feature : Read Unit := do
  tag 0
  let f ← byte
  need (1 ≤ f && f ≤ 19) "unknown x86-64 feature"

-- terms/proposition.rs, DeclarationIdentity. Only the floating-point
-- projection and fixed-operation application clauses are used here.
-- The authenticated declarations supply the contract digests. Reading
-- a proof clause never licenses a corresponding executable effect.
private def floatIdentity : Read Unit := do
  let n ← count
  for i in [0:n] do
    tag 3
    let format ← byte
    need ([1,2].contains format) "unknown float identity format"
    tag 4
    match ← byte with
    | 0 =>
      scalarTermWith true
      skip 38 -- projection format, operation, declaration, version, digest
    | 1 =>
      tag 0 -- fixed semantic operation
      skip 35 -- operation, catalog version, digest
      tag format
      table do
        match ← byte with
        | 0 => tag format
        | 1 => need ((← word32) < i) "unknown float operand"
        | _ => throw "unsupported float operand"
    | _ => throw "unsupported float identity"
  need ((← word32) < n && (← word32) < n) "unknown identity operand"

def propositionWith (cli storage : Bool) : Read Unit := postorder do
  match ← byte with
  | 1 => pure () -- truth
  | 2 => need cli "unexpected falsehood"
  | 4 | 5 | 6 => scalarTermWith cli; scalarTermWith cli
  | 7 => return ← count -- conjunction
  | 8 => need cli "unexpected implication"; return 2
  | 10 => need storage "unexpected disjunction"; return ← count
  | 23 => need cli "unexpected declaration identity"; floatIdentity
  | 30 => need cli "unexpected CPU feature"; x86Feature
  | 16 => integerTerm cli; integerTerm cli -- mathematical integer inequality
  | _ => throw s!"unsupported proposition at {(← get).pos-1}"
  return 0

def propositionFor := propositionWith false

def siteProposition := propositionFor false

end Omega.Synchronization.Compiler.SiteWire
