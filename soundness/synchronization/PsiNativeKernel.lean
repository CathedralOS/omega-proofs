import PsiNativeEntry
import PsiNativePolicy

open Omega.Synchronization.X64

-- Only this final IO action is foreign. The fallback cannot report success.
@[extern "omega_psi_exec_page"]
private def launch (_page : @& ByteArray) : IO UInt32 := pure 125

def main (args : List String) : IO UInt32 := do
  let [mode, image, cert, elf] := args | do
    IO.eprintln "usage: omega-psi-native (v1|saved) IMAGE CERTIFICATE ELF"
    return 2
  try
    let input ← IO.FS.readBinFile image
    let evidence ← IO.FS.readBinFile cert
    let page ← IO.FS.readBinFile elf
    if page.size != 4096 then
      IO.eprintln "rejected (native admission)"
      return 1
    let some checked := request deployment mode input evidence page | do
      IO.eprintln "rejected (native admission)"
      return 1
    launch checked
  catch _ =>
    IO.eprintln "rejected (file I/O)"
    return 1
