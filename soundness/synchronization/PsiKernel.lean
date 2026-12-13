import PsiDispatch

open Omega.Synchronization.Psi

-- The standalone host has no child process, guest I/O, observer or alternate
-- execution engine. A format error cannot cause fallback to another loader.
def main (args : List String) : IO UInt32 := do
  let [format, source, image, certificate] := args | do
    IO.eprintln "usage: omega-psi-kernel (psisync|psiterm) REFERENCE IMAGE RANKS"
    return 2
  let refBytes ← IO.FS.readBinFile source
  let bytes ← IO.FS.readBinFile image
  let cert ← IO.FS.readBinFile certificate
  let result := match format with
    | "psisync" => runBytes refBytes bytes cert
    | "psiterm" => enter refBytes bytes cert .internal
    | _ => none
  match result with
  | none =>
    IO.eprintln "rejected (format, reference, image or certificate)"
    return 1
  | some _ =>
    IO.println "completed"
    return 0
