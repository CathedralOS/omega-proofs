import PsiDispatch

open Omega.Synchronization.Psi

-- Never read an unbounded reply. One byte beyond the largest valid
-- proposal distinguishes an oversized response from an exact match.
private def readProposal (h : IO.FS.Handle) (remaining : Nat) (out : ByteArray) :
    IO ByteArray := do
  match remaining with
  | 0 => return out
  | n + 1 =>
    let bytes ← h.read 1
    if bytes.isEmpty then return out
    readProposal h n (out ++ bytes)

-- This subprocess only decodes. A zero prefix prevents a legacy observer
-- from executing the image. No file path or admission verdict is passed.
private def project (decoder : String) (image : ByteArray) : IO DecoderResult := do
  let child ← do
    let (input, child) ← (← IO.Process.spawn {
      cmd := decoder, stdin := .piped, stdout := .piped }).takeStdin
    input.write (ByteArray.mk #[0] ++ image)
    input.flush
    pure child
  let reply ← readProposal child.stdout 139 .empty
  if reply.size > 138 then
    child.kill
    let _ ← child.wait
    return .external 1 reply
  return .external (← child.wait) reply

def main (args : List String) : IO UInt32 := do
  let source :: image :: certificate :: decoders := args | do
    IO.eprintln "usage: psi-saved REFERENCE IMAGE RANKS [DECODER | --kernel]"
    return 2
  let refBytes ← IO.FS.readBinFile source
  let bytes ← IO.FS.readBinFile image
  let cert ← IO.FS.readBinFile certificate
  let some row := validateBytes refBytes bytes cert | do
    IO.eprintln "rejected (reference, image or certificate)"
    return 1
  let proposal ← match decoders with
    | [] =>
      IO.println s!"validated {row.length} saved operations"
      return 0
    | ["--kernel"] => pure DecoderResult.internal
    | [decoder] => project decoder bytes
    | _ => return 2
  let some count := enter refBytes bytes cert proposal | do
    IO.eprintln "rejected (decoder or dispatch mismatch)"
    return 1
  IO.println s!"completed {count} saved operations"
  return 0
