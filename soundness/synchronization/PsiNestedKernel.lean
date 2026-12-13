import PsiNestedAdmission

open Omega.Synchronization.Psi.Nested

-- Only the IRQ delivery policy is selectable. Neither policy may affect
-- admission. The universal theorem permits a fresh choice at every site.
def main (args : List String) : IO UInt32 := do
  let [policy, source, image, cert] := args | do
    IO.eprintln "usage: omega-psi-nested (deliver|skip) REFERENCE IMAGE RANKS"
    return 2
  unless policy == "deliver" || policy == "skip" do return 2
  let reference ← IO.FS.readBinFile source
  let executable ← IO.FS.readBinFile image
  let ranks ← IO.FS.readBinFile cert
  let some count := run reference executable ranks (policy == "deliver") | do
    IO.eprintln "rejected (reference, structured worker or certificate)"
    return 1
  IO.println s!"completed {count} worker(s)"
  return 0
