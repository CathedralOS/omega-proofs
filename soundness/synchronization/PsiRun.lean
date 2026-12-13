import PsiBoundary

def main (args : List String) : IO UInt32 := do
  let [source, image, certificate] := args | do
    IO.eprintln "usage: psi-sync REFERENCE IMAGE RANKS"
    return 2
  let refBytes ← IO.FS.readBinFile source
  let bytes ← IO.FS.readBinFile image
  let cert ← IO.FS.readBinFile certificate
  match Omega.Synchronization.Psi.runBytes refBytes bytes cert with
  | some count =>
    IO.println s!"completed {count} worker(s)"
    return 0
  | none =>
    IO.eprintln "rejected (reference, image or certificate)"
    return 1
