import PsiWasmBytes

open Omega.Synchronization.Compiler.SavedOutput
open Omega.Synchronization.Compiler.WasmBytes

-- Independently restate build_constant_add_psiart_v4(19,23,true).
-- The checked file is the complete published module in the compiler test.
private def source : Source :=
  ⟨1, [.literal 1 19, .literal 2 23, .binary 3 .add 1 2], some 3⟩

private def input : Input :=
  ⟨some 1, true, false, [], [], 0,
   [[.word (.const 19), .word (.const 23), .word .add]], true⟩

private def advance : Nat → Machine → Option Machine
  | 0, m => some m
  | n+1, m => (step m).bind (advance n)

private def accepts (image : Bytes) : Bool := Id.run do
  if !validate input source image then return false
  let some bs := unpack image | return false
  -- Three scalar instructions leave 42. Without a proc_exit import
  -- the freestanding nonzero exit is represented by unreachable.
  return advance 3 (.run bs []) == some (.run wordExit [42]) &&
    advance 7 (.run bs []) == some (.halt .trap)

private def controls (image : Bytes) : Bool :=
  let unitInput : Input := { input with returnsWord := false, blocks := [[]] }
  let unitSource : Source := ⟨1, [], none⟩
  let zero : Source := ⟨1, [.literal 1 19, .literal 2 19, .binary 3 .sub 1 2], some 3⟩
  let zeroInput := { input with blocks := [[.word (.const 19), .word (.const 19), .word .sub]] }
  let zeroCode : Bytes := [66,19,66,19,125] ++ wordExit
  let mult : Source := ⟨1, [.literal 1 64, .literal 2 2, .binary 3 .mul 1 2], some 3⟩
  let multInput := { input with blocks := [[.word (.const 64), .word (.const 2), .word .mul]] }
  let multCode : Bytes := [66,192,0,66,2,126] ++ wordExit
  validate unitInput unitSource (envelope unitExit) &&
    advance 1 (.run unitExit []) == some (.halt .normal) &&
    validate zeroInput zero (envelope zeroCode) &&
    advance 7 (.run zeroCode []) == some (.halt .normal) &&
    validate multInput mult (envelope multCode) &&
    advance 3 (.run multCode []) == some (.run wordExit [128]) &&
    readI64 10 [127] == some (UInt64.ofNat (2^64 - 1), []) &&
    readI64 10 [128,128,128,128,128,128,128,128,128,127] == some (UInt64.ofNat (2^63), []) &&
    (readI64 10 [128,128,128,128,128,128,128,128,128,1]).isNone &&
    (readI64 10 [147,0]).isNone && (readI64 10 [255,127]).isNone &&
    !validate { input with slots := true } source image &&
    !validate { input with others := [[76]] } source image &&
    !validate { input with complete := false } source image &&
    !validate { input with entry := some 2 } source image &&
    !validate input { source with result := some 2 } image &&
    !validate input { source with code := [.literal 1 19, .literal 2 23, .binary 3 .add 2 1] } image &&
    !validate input source (image ++ [0]) && !validate input source image.dropLast

def main (args : List String) : IO UInt32 := do
  let file :: mutations := args | return 1
  let image := (← IO.FS.readBinFile file).data.toList
  unless accepts image && controls image do
    IO.eprintln "saved-wasm32 image or control rejected"
    return 1
  for path in mutations do
    if validate input source (← IO.FS.readBinFile path).data.toList then
      IO.eprintln s!"saved-wasm32 accepted mutation {path}"
      return 1
  IO.println s!"saved-wasm32 entry=1 bytes={image.length} result=42 outcome=trap rejected={mutations.length}"
  return 0
