import PsiSaved

open Omega.Synchronization.Psi

-- Only the validated buffer crosses the process boundary. Never pass a
-- pathname for the interpreter to reopen. Drop stdin before reading stdout.
private def execute (runner : String) (image : ByteArray) (row : List Op) : IO Bool := do
  let child ← do
    let (input, child) ← (← IO.Process.spawn {
      cmd := runner, stdin := .piped, stdout := .piped }).takeStdin
    input.write image
    input.flush
    pure child
  let trace ← child.stdout.readBinToEnd
  let status ← child.wait
  return verifyReceipt row status trace

def main (args : List String) : IO UInt32 := do
  let source :: image :: certificate :: runners := args | do
    IO.eprintln "usage: psi-saved REFERENCE IMAGE RANKS [INTERPRETER]"
    return 2
  let refBytes ← IO.FS.readBinFile source
  let bytes ← IO.FS.readBinFile image
  let cert ← IO.FS.readBinFile certificate
  let some row := validateBytes refBytes bytes cert | do
    IO.eprintln "rejected (reference, image or certificate)"
    return 1
  match runners with
  | [] => IO.println s!"validated {row.length} saved operations"
  | [runner] =>
    unless ← execute runner bytes row do
      IO.eprintln "rejected (interpreter exit or trace mismatch)"
      return 1
    IO.println s!"completed {row.length} saved operations with matching trace"
  | _ => return 2
  return 0
