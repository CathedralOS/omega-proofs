import PsiExitOrigin

open Omega.Synchronization.Compiler

-- Locate the field by walking the image. No external offsets or facts.
def main (args : List String) : IO Unit := do
  if let ["--empty", path] := args then
    let image ← IO.FS.readBinFile path
    let some (.empty entry pos) := ExitWire.catalog? image |
      throw (IO.userError "Missing an empty boundary table")
    unless image.extract pos (pos + 4) == ByteArray.mk #[0,0,0,0] do
      throw (IO.userError "Wrong zero-count position")
    for bit in [:32] do
      let i := pos + bit / 8
      let changed := image.set! i (UInt8.ofNat (2 ^ (bit % 8)))
      if let some (.empty ..) := ExitWire.catalog? changed then
        throw (IO.userError s!"Count bit {bit} was ignored")
    IO.println s!"empty-entry={entry} count-offset={pos} rejected=32"
    return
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
  -- A zero count and an empty calling-signature count on their own
  -- would let this altered image masquerade as a boundary-free one.
  let locate : ExitWire.Read Nat := do
    discard ExitWire.envelope
    ExitWire.structural
    return (← get).pos
  let .ok (pos, _) := locate.run ⟨image,0,image.size,0⟩ |
    throw (IO.userError "Missing physical table position")
  let erased := image.extract 0 pos ++ ExitOrigin.le64 0 ++ image.extract (pos + 8) image.size
  let .ok ((ids, .empty entry atPos), _) := ExitWire.observe.run ⟨erased,0,erased.size,0⟩ |
    throw (IO.userError "Expected apparently empty table")
  unless ids == [d.publicId, d.primitive] && entry == d.entry && pos == atPos &&
      (ExitWire.catalog? erased).isNone do
    throw (IO.userError "A zero count hid a declared exit")
  IO.println s!"requirement-offset={d.requirementPos} boundary-offset={pos} rejected=75"
