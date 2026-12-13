import PsiParallelHost
import PsiParallelPolicy

open Omega.Synchronization.Psi Omega.Synchronization.Parallel

@[extern "omega_psi_parallel_table"]
private def linked : IO ByteArray := pure ByteArray.empty

@[extern "omega_psi_parallel_arch"]
private def architecture : IO UInt32 := pure 0

@[extern "omega_psi_parallel_cpus"]
private def cpus : IO UInt32 := pure 0

@[extern "omega_psi_parallel_call"]
private def invoke (_expected : @& ByteArray) (_slot _addr : UInt32) : IO UInt32 := pure 0xffffffff

-- Never leave another worker waiting for a lock after a host failure.
private def failed {α : Type} : IO α := do
  IO.eprintln "rejected (parallel runtime)"
  IO.Process.exit 125

private def worker (arch : Arch) (t : Nested.Thread) (deliver : Bool)
    (startGate : IO.Promise Unit) : IO Nat := do
  try
    let _ ← IO.wait startGate.result!
    let mut localState := t
    while !Nested.finished localState do
      let result ← match dispatch arch localState with
        | none => pure 0
        | some call => invoke call.code call.entry call.address
      match decideReply localState deliver result with
      | .failed => return ← failed
      | .advance next => localState := next
      | .retry => IO.sleep 1
    return localState.sent.foldl (fun bits x => bits ||| (1 <<< x)) 0
  catch _ => failed

def main (args : List String) : IO UInt32 := do
  let [policy, imagePath, certPath] := args | do
    IO.eprintln "usage: omega-psi-parallel (deliver|skip) IMAGE CERTIFICATE"
    return 2
  if policy != "deliver" && policy != "skip" then return 2
  try
    let image ← IO.FS.readBinFile imagePath
    let cert ← IO.FS.readBinFile certPath
    let code ← linked
    let some (a,k) := prepare pinnedMode pinnedGeneration pinnedReference image cert
        (← architecture) (← cpus).toNat code.data.toList | do
      IO.eprintln "rejected (parallel admission)"
      return 1
    let gate ← IO.Promise.new
    let mut tasks := #[]
    for i in List.finRange k.count do
      let t := Nested.initial k.program i
      tasks := tasks.push (← IO.asTask (worker a.arch t (policy == "deliver") gate) .dedicated)
    gate.resolve ()
    let mut signals := 0
    for task in tasks do
      let .ok published ← IO.wait task | return ← failed
      signals := signals ||| published
    IO.println s!"completed (workers={tasks.size}, signals={signals})"
    return 0
  catch _ =>
    IO.eprintln "rejected (file I/O)"
    return 1
