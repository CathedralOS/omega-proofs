import PsiCoopEntry
import PsiCoopPolicy

open Omega.Synchronization.Coop
open Omega.Synchronization.Psi

-- Both foreign calls fail closed in an interpreter without the native ABI.
@[extern "omega_psi_coop_table"]
private def linked : IO ByteArray := pure ByteArray.empty

@[extern "omega_psi_coop_call"]
private def native (_code : @& ByteArray) (_slot _input : UInt32) : IO UInt64 :=
  pure 0xffffffffffffffff

private def dispatch : Option Call → IO (Option Reply)
  | none => pure (some (0, false))
  | some q => do
    let code := ByteArray.mk (primitive q.op q.bit).toArray
    let pair ← native code (slot q.op q.bit).toUInt32 (UInt32.ofBitVec q.input)
    if pair >>> 32 > 1 then return none
    return some (pair.toUInt32.toBitVec, pair >>> 32 == 1)

def main (args : List String) : IO UInt32 := do
  let ["single", imagePath, certPath, hintsPath] := args | do
    IO.eprintln "usage: omega-psi-coop single IMAGE CERTIFICATE PREFERENCES"
    return 2
  try
    let image ← IO.FS.readBinFile imagePath
    let cert ← IO.FS.readBinFile certPath
    let hints ← IO.FS.readBinFile hintsPath
    let bytes ← linked
    let psi : V3.ProductionArtifact :=
      ⟨⟨.nested, pinnedGeneration, pinnedReference, image⟩, some cert.data.toList⟩
    let artifact : Artifact := ⟨psi, 1, bytes.data.toList⟩
    let some final ← run dispatch artifact hints.data.toList | do
      IO.eprintln "rejected (cooperative execution)"
      return 1
    IO.println s!"completed (locks={final.locks.toNat}, signals={final.signals.toNat})"
    return 0
  catch _ =>
    IO.eprintln "rejected (file I/O)"
    return 1
