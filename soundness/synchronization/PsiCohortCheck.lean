import PsiCohort

open Omega.Synchronization.Compiler.Cohort

private def readCopy (image record : String) : IO Retained := do
  return ⟨← IO.FS.readBinFile image, ← IO.FS.readBinFile record⟩

def main (args : List String) : IO Unit := do
  let published :: rest := args | throw (IO.userError "Expected a published Psi file")
  let copies ← match rest with
    | [a, x] => do pure [← readCopy a x]
    | [a, x, b, y] => do pure [← readCopy a x, ← readCopy b y]
    | _ => throw (IO.userError "Expected one or two retained image and identity pairs")
  unless (check (← IO.FS.readBinFile published) copies).isSome do
    throw (IO.userError "Unsupported or mismatched Psi publication identity")
  IO.println s!"publication-identities={copies.length}"
