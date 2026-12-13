import PsiScopes

open Omega.Synchronization.Psi

def main (args : List String) : IO UInt32 := do
  let [input, refPath, imagePath] := args | do
    IO.eprintln "usage: PsiScopesRun.lean INPUT.scoped NEW.sync NEW.psisync"
    return 2
  try
    let source ← IO.FS.readBinFile input
    let some reference := Scopes.lower source | do
      IO.eprintln "rejected (scope syntax or expansion)"
      return 1
    let some rows := Nested.reference? reference | return 1
    IO.FS.withFile refPath .writeNew fun h => h.write reference
    IO.FS.withFile imagePath .writeNew fun h => h.write ⟨(Nested.encode rows).toArray⟩
    IO.println s!"expanded {rows.length} worker(s)"
    return 0
  catch _ =>
    IO.eprintln "rejected (file I/O)"
    return 1
