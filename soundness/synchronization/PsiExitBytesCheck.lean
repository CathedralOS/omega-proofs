import PsiExitOrigin

open Omega.Synchronization.Compiler

-- Locate the field by walking the image. No external offsets or facts.
def main (args : List String) : IO Unit := do
  let [path, publicId, primitive] := args | throw (IO.userError "Expected image and exit IDs")
  let image ← IO.FS.readBinFile path
  let some d := ExitWire.decode? image | throw (IO.userError "Unsupported exit declarations")
  unless toString d.publicId == publicId && toString d.primitive == primitive &&
      ExitOrigin.field image d == ExitOrigin.le64 d.publicId do
    throw (IO.userError "Publication disagrees with the decoded public requirement")
  for bit in [:64] do
    let i := d.requirementPos + bit / 8
    let changed := image.set! i (image[i]! ^^^ UInt8.ofNat (2 ^ (bit % 8)))
    if (ExitWire.decode? changed).isSome then
      throw (IO.userError s!"Requirement bit {bit} was ignored")
  -- Bad envelopes and shorter semantic sections cannot borrow bytes
  -- from companion sections, even when the total file length is correct.
  let shortened := (image.extract 0 (image.size - 1))
  for altered in [shortened, image.push 0, image.set! 0 0, image.set! 8 3,
                  image.set! 26 2, image.set! 35 0, image.set! 43 67,
                  image.set! 45 0, image.set! (d.requirementPos - 1) 1] do
    if (ExitWire.decode? altered).isSome then throw (IO.userError "Invalid framing accepted")
  -- The ordinary regression producer has a v4 header without debug data.
  unless image[26]! == 0 do throw (IO.userError "Unexpected regression header")
  let bodySize := d.requirementPos - 35 + 7
  let shorter := image.extract 0 10 ++ ExitOrigin.le64 bodySize ++
    ExitOrigin.le64 (image.size - 36 - bodySize) ++ (ByteArray.mk #[0]) ++
    ExitOrigin.le64 1 ++ image.extract 35 image.size
  if (ExitWire.decode? shorter).isSome then throw (IO.userError "Read past semantic end")
  IO.println s!"requirement-offset={d.requirementPos} rejected=74"
