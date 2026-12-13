import PsiScopesSafety

open Omega.Synchronization.Psi

private def source (line : String) := (line ++ "\nreturn\n").toUTF8

private def admit (input : ByteArray) (ranks : Bytes) : Bool := Id.run do
  let some reference := Scopes.lower input | return false
  let some rows := Nested.reference? reference | return false
  let image := ByteArray.mk (Nested.encode rows).toArray
  let generation := "scope-test-epoch".toUTF8
  let payload : V3.Payload := ⟨.nested, generation, reference, image⟩
  let some certificate := V3.issue payload ranks | return false
  return (V3.start ⟨payload, some certificate⟩).isSome

private def ensure (ok : Bool) (label : String) : IO Unit := do
  unless ok do throw (IO.userError s!"Unexpected scope result ({label})")

def main : IO Unit := do
  let ranks : Bytes := [2, 1] ++ List.replicate 13 0
  let limit := "repeat:15 acquire:1 release:1 return complete:1 complete:2 complete:3 return"
  ensure (admit (source limit) ranks) "64 expanded nodes"
  let malformed := [
    "scope:0 return return", "scope:16 return return", "scope:01 return return",
    "repeat:0 return return", "repeat:16 return return", "repeat:01 return return",
    "scope:1 return", "scope:1 return return return", "repeat:2 return",
    "repeat:2  return return", "repeat:+1 return return", "loop:1 return return",
    "complete:4 " ++ limit, "repeat:15 repeat:15 return return return",
    String.join (List.replicate 31 "repeat:15 ") ++ "return" ++
      String.join (List.replicate 31 " return")]
  for line in malformed do
    ensure (Scopes.lower (source line)).isNone line
  ensure (Scopes.lower ⟨#[255]⟩).isNone "UTF-8"
  ensure (Scopes.lower (String.join (List.replicate 17 "return\n")).toUTF8).isNone "workers"
  let unsafePrograms := [
    "scope:1 release:1 return return",
    "scope:1 acquire:2 return return",
    "scope:1 scope:1 return return return",
    "scope:2 scope:1 return return return",
    "scope:1 return release:1 return",
    "repeat:2 acquire:1 return return",
    "repeat:2 wait:1 complete:1 return return"]
  for line in unsafePrograms do
    ensure (Scopes.lower (source line)).isSome line
    ensure (!(admit (source line) ranks)) line
  let input ← IO.FS.readBinFile "examples/scoped.scoped"
  let expected ← IO.FS.readBinFile "examples/scoped.sync"
  let image ← IO.FS.readBinFile "examples/scoped.psisync"
  let some reference := Scopes.lower input | throw (IO.userError "Invalid example")
  let some rows := Nested.reference? reference | throw (IO.userError "Invalid reference")
  ensure (reference.data == expected.data && Nested.encode rows == image.data.toList)
    "example translation"
  ensure (admit input ranks) "example certificate"
  ensure (!(admit input (List.replicate 15 0))) "broken rank order"
  IO.println "PSISYNC scoped locks and bounded repetition checks passed."
