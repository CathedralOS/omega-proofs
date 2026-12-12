import PsiNativeInput

open Omega.Synchronization.Compiler.NativeInput

-- Check the reviewed discriminator on all byte values. The surrounding
-- scan and both call sites are pinned separately for source review.
private def read (source : String) : Option UInt8 := do
  let [_, body] := source.splitOn "\nfn reviewed(row: SynchronizationRow) -> bool {\n    match row {\n        SynchronizationRow::Other(" | none
  let [number, _] := body.splitOn ") => true,\n        SynchronizationRow::MayBlock => true,\n        SynchronizationRow::BoundaryCall(_) => true,\n        SynchronizationRow::ProcessExit(_) => true,\n        SynchronizationRow::Other(_) => false,\n    }\n}\n" | none
  let n ← number.toNat?
  guard (n < 256 && toString n == number)
  return n.toUInt8

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the Rust native discriminator")
  let some permitted := read (← IO.FS.readFile path)
    | throw (IO.userError "Unexpected Rust native syntax")
  for n in [:256] do
    unless (permitted == n.toUInt8) == reviewed (.other n.toUInt8) do
      throw (IO.userError "Unreviewed Rust native input")
  IO.println "Reviewed the native input rule for all 256 ordinary tags and three typed alternatives."
