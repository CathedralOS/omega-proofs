import PsiEntryNames

open Omega.Synchronization.Compiler.EntryNames

private def le64 (n : Nat) : ByteArray :=
  ⟨((List.range 8).map fun i => UInt8.ofNat (n / 256^i)).toArray⟩

private def reject (b : ByteArray) (reason : String) : IO Unit := do
  if (decode? b).isSome then throw (IO.userError s!"Accepted {reason}")

-- Check a real Linux fixture with no debug map. Derive the metadata
-- position from byte zero, then mutate lengths, names, IDs and framing.
def main (args : List String) : IO Unit := do
  let [path, expected] := args | throw (IO.userError "Expected image and entry name")
  let b ← IO.FS.readBinFile path
  let some d := decode? b | throw (IO.userError "Missing published names")
  let some f := header? b | throw (IO.userError "Missing header")
  let n := d.names.length
  unless b[26]! == 0 && d.entry == 1 && d.names.lookup 1 == some expected &&
      n > 1 && n < 16384 && expected.utf8ByteSize < 128 do
    throw (IO.userError "Unexpected entry fixture")
  let id := f.start + (if n < 128 then 1 else 2)
  let name := id + 9
  let after := name + expected.utf8ByteSize
  unless b.extract name after == expected.toUTF8 && b.extract (after+1) (after+9) == le64 2 do
    throw (IO.userError "Missing physical entry or second machine")
  for bit in [:64] do
    let i := f.publication + bit / 8
    reject (b.set! i (b[i]! ^^^ UInt8.ofNat (2 ^ (bit % 8)))) s!"metadata length bit {bit}"
  let changes := [(8,3),(26,2),(35,0),(45,0),(48,0),(49,0),(56,1),
                  (id,0),(id,2),(after+1,1),(id+8,0),(name,255),(after,1)]
  for (index, replacement) in changes do
    reject (b.set! index replacement) s!"mutation at {index}"
  reject (b.extract 0 (f.stop-4) ++ ByteArray.mk #[0,0,0,0] ++ b.extract f.stop b.size)
    "zero source column"
  reject (b.extract 0 f.publication ++ le64 0 ++ b.extract f.start b.size)
    "zero metadata length"
  reject (b.extract 0 27 ++ le64 0 ++ b.extract 35 f.publication)
    "missing publication"
  reject (b.extract 0 (b.size-1)) "truncation"
  reject (b.push 0) "trailing byte"
  -- Keep physical section lengths consistent. Encode the same count
  -- using a redundant high zero, otherwise leave the machine table intact.
  let overlong := b.extract 0 27 ++ le64 (f.size+1) ++ b.extract 35 f.publication ++
    le64 (f.metadata+1) ++ b.extract f.start (id-1) ++
    ByteArray.mk #[(b[id-1]! ||| 128),0] ++ b.extract id b.size
  reject overlong "noncanonical machine count"
  -- A same-length spelling change is well-formed. It must be observable
  -- by the caller comparing with the independently selected source name.
  let some renamed := decode? (b.set! name 88) | throw (IO.userError "Lost renamed entry")
  unless renamed.names.lookup d.entry != some expected do
    throw (IO.userError "Ignored changed spelling")
  IO.println s!"machines={n} entry={expected} name-offset={name} rejected={64 + changes.length + 6} renamed=observed"
