import Lean

open Lean System

/-- Lean's private module data contains the fully elaborated constants, including
the theorem bodies that an exported module may expose as axioms. -/
def scanModule (lib file : FilePath) : IO Unit := do
  let name ← moduleNameOfFileName file (some lib)
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then
      files := files.push part
  let parts ← readModuleDataParts files
  let some (first, _) := parts[0]? | throw <| IO.userError s!"empty module {name}"
  let some (last, _) := parts.back? | throw <| IO.userError s!"empty module {name}"
  if first.isModule && parts.size != 3 then
    throw <| IO.userError s!"incomplete module data for {name}"
  let mut exported : NameSet := {}
  for n in first.constNames do
    exported := exported.insert n
  let mut publicNames := #[]
  let mut privateNames := #[]
  for info in last.constants do
    if let .thmInfo thm := info then
      if exported.contains thm.name then
        publicNames := publicNames.push thm.name.toString
      else
        privateNames := privateNames.push thm.name.toString
  IO.println <| (Json.mkObj [
    ("module", toJson name.toString),
    ("exported", toJson publicNames.qsortOrd),
    ("private", toJson privateNames.qsortOrd)
  ]).compress

def main (args : List String) : IO Unit := do
  let lib :: paths := args | throw <| IO.userError "expected a compiled library root and module paths"
  let lib : FilePath := lib
  for path in paths do
    scanModule lib (lib / path)
