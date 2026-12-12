import PsiPublish

def main (args : List String) : IO UInt32 := do
  let [source, compact, certificate, output] := args | do
    IO.eprintln "usage: psi-publish REFERENCE PSISYNC RANKS NEW-PSITERM"
    return 2
  let refBytes ← IO.FS.readBinFile source
  let bytes ← IO.FS.readBinFile compact
  let cert ← IO.FS.readBinFile certificate
  let some image := Omega.Synchronization.Psi.publish refBytes bytes cert | do
    IO.eprintln "rejected (reference, image or certificate)"
    return 1
  IO.FS.withFile output .writeNew fun f => f.write image
  IO.println s!"published {image.size} bytes"
  return 0
