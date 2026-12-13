import PsiPortableAdmission

open Omega.Synchronization.Psi.Portable

def main (args : List String) : IO UInt32 := do
  let [reference, artifact] := args | do
    IO.eprintln "usage: omega-psi-unit REFERENCE ARTIFACT"
    return 2
  let source ← IO.FS.readBinFile reference
  let bytes ← IO.FS.readBinFile artifact
  unless runArtifact source bytes do
    match project bytes with
    | none => IO.eprintln "rejected (unsupported artifact)"
    | some graph =>
      if certify graph then IO.eprintln "rejected (reference)"
      else IO.eprintln "rejected (call graph)"
    return 1
  IO.println "completed"
  return 0
