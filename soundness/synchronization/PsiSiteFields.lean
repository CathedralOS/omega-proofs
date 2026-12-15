import PsiExitBytes

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- declaration-encoding/src/{wire,terms/scalar_types}.rs. Each ID takes
-- eight bytes. A qualification set is allowed to be zero.
def ids : Read Unit := table nonzero

def integerType : Read Unit := do
  match ← byte with
  | 1 | 2 =>
    let bits ← word16
    need (0 < bits && bits ≤ 4096) "invalid fixed width"
  | 3 =>
    let bits ← word16
    need (0 < bits && bits ≤ 128) "invalid address width"
  | 4 | 5 => pure () -- unbounded integers have no width
  | _ => throw s!"unknown integer carrier at {(← get).pos-1}"

def scalarType : Read Unit := do
  match ← byte with
  | 1 => pure () -- Boolean
  | 2 => integerType
  | 3 =>
    let format ← byte
    need (format == 1 || format == 2) "invalid floating point format"
  | 4 => nonzero -- callable contract ID
  | _ => throw s!"unknown scalar type at {(← get).pos-1}"

def valueDecl : Read Unit := do nonzero; scalarType; discard word64

def access : Read Unit := do
  let mode ← byte
  need (1 ≤ mode && mode ≤ 4) "invalid structural access"

def multiplicity : Read Unit := do
  let kind ← byte
  need (1 ≤ kind && kind ≤ 3) "invalid structural multiplicity"

-- places.rs. An operand path cannot include a representation view or a
-- wildcard. A field here is a four-byte index into the identity table.
private def projection (qualification : Bool) : Read Unit := do
  match ← byte with
  | 1 => ident
  | 2 => discard word64 -- fixed index
  | 3 => pure () -- referent
  | 4 => discard word64; discard word64 -- fixed range
  | 6 => nonzero; nonzero -- runtime index and obligation
  | 7 => nonzero -- case
  | 8 =>
    need qualification "representation view in operand"
    nonzero
    if ← flag then scalarType
  | 10 => need qualification "wildcard in operand"
  | _ => throw s!"unknown structural path segment at {(← get).pos-1}"

def path : Read Unit := table (projection false)
def qualificationPath : Read Unit := table (projection true)
def pathQualification : Read Unit := do qualificationPath; nonzero

-- structural_fields.rs. The canonical field path has its own tags and
-- stores a full field ID. In particular tags 3 and 4 differ from Path.
def fieldPath : Read Unit := table do
  match ← byte with
  | 1 | 3 => nonzero -- field or case
  | 2 => discard word64
  | 4 => pure () -- referent
  | _ => throw s!"unknown canonical field segment at {(← get).pos-1}"

def argument : Read Unit := do nonzero; access; path
def arguments : Read Unit := table argument

private def qualifications : Read Unit := do
  ids
  table pathQualification -- projected
  table pathQualification -- additional input

-- callable-encoding/src/signatures.rs
def structuralParameter : Read Unit := do
  nonzero; discard word32 -- place, position
  nonzero; multiplicity; access
  qualifications

-- structural_result_wire.rs. Route indices are encoded in eight bytes
-- and decoded as u32. The final list consists of claim IDs and paths.
def structuralResult : Read Unit := do
  nonzero; nonzero; multiplicity
  qualifications
  table do
    nonzero
    need ((← word64) < 4294967296) "route index out of range"
  table do nonzero; path

end Omega.Synchronization.Compiler.SiteWire
