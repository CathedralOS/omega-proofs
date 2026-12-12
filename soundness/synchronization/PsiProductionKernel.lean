import PsiEntry

open Omega.Synchronization.Psi.V3

private def reject : IO UInt32 := do
  IO.eprintln "rejected (production admission)"
  return 1

def main (args : List String) : IO UInt32 := do
  let mode :: format :: generation :: source :: image :: input :: rest := args | do
    IO.eprintln "usage: omega-psi-production (issue|deliver|skip) (v1|v2|saved) GENERATION REFERENCE IMAGE (RANKS NEW-CERTIFICATE|CERTIFICATE)"
    return 2
  if (mode == "issue" && rest.length != 1) || (mode != "issue" && !rest.isEmpty) then
    return 2
  try
    let epoch ← IO.FS.readBinFile generation
    let reference ← IO.FS.readBinFile source
    let bytes ← IO.FS.readBinFile image
    let evidence ← IO.FS.readBinFile input
    match request mode format epoch reference bytes evidence with
    | some (.issued certificate) =>
      let [path] := rest | return 2
      IO.FS.withFile path .writeNew fun h => h.write ⟨certificate.toArray⟩
      IO.println "issued"
      return 0
    | some (.completed _) =>
      IO.println "completed (certified Psi)"
      return 0
    | none => reject
  catch _ =>
    IO.eprintln "rejected (file I/O)"
    return 1
