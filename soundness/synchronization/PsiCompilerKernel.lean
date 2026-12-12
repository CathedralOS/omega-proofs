import PsiCompilerSafety

open Omega.Synchronization.Compiler

private def reject : IO UInt32 := do
  IO.eprintln "rejected (Omega synchronization contract)"
  return 1

-- Only completed compiler output is publishable. A failed check never
-- opens the destination. Nothing in this driver dispatches ordinary Psi.
def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["run", epoch, source, file] =>
      let p := OmegaProgram.mk (← IO.FS.readBinFile source) (← IO.FS.readBinFile epoch)
      let e := Executable.mk p (← IO.FS.readBinFile file).data.toList
      let some _ := run e | return ← reject
      IO.println "completed (certified Omega source)"
      return 0
    | "compile" :: epoch :: source :: target :: args =>
      let p := OmegaProgram.mk (← IO.FS.readBinFile source) (← IO.FS.readBinFile epoch)
      let image ← match args with
        | [] => pure ((elaborate p).map (·.image))
        | [proposal] => pure (some (← IO.FS.readBinFile proposal))
        | _ => pure none
      let some code := image | return ← reject
      let some e := compile p code | return ← reject
      IO.FS.withFile target .writeNew fun h => h.write ⟨e.file.toArray⟩
      IO.println "compiled (certified Omega source)"
      return 0
    | ["measure", epoch, list] =>
      let generation ← IO.FS.readBinFile epoch
      unless generation.size == 16 do return ← reject
      for name in (← IO.FS.readFile list).splitOn "\n" do
        if name.isEmpty then continue
        let p := OmegaProgram.mk (← IO.FS.readBinFile name) generation
        let some plan := elaborate p | continue
        let some e := compile p plan.image | continue
        if (run e).isSome then IO.println name
      return 0
    | _ =>
      IO.eprintln "usage: compile GENERATION MAIN.omg NEW-FILE [PROPOSAL] | run GENERATION MAIN.omg FILE | measure GENERATION FILE-LIST"
      return 2
  catch _ =>
    IO.eprintln "rejected (file I/O)"
    return 1
