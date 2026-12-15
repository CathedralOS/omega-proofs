import PsiCompatibilityCheck

namespace OutputExamples
open Omega.Synchronization.Compiler ExitWire

private def requireCheck (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"Output-only fixture changed at {label}")

-- Locate the actual reference independently of the parser. The fixture
-- uses reference 18 to array 11. Type 10 is a constrained array with the
-- same physical element ID and length.
private def reference (bytes : ByteArray) : IO Unit := do
  let some ((_,_,spans),c) := (serviceEnvelope.run ⟨bytes,0,bytes.size,0⟩).toOption
    | throw (IO.userError "Missing output service envelope")
  let read := structuralWithServices true spans
  let some ((_,roots),stop) := (read.run c).toOption | throw (IO.userError "Missing output services")
  requireCheck (roots == [1,2] && !((structuralWithServices true).run c).isOk) "legacy scope"
  let pattern := ByteArray.mk #[7,11,0,0,0,0,0,0,0,2]
  let positions := (List.range (stop.pos-c.pos)).filterMap fun offset =>
    let i := c.pos + offset
    if bytes[i]? == some 7 && bytes.extract i (i+pattern.size) == pattern then some i else none
  let [pos] := positions | throw (IO.userError "Expected exactly one shared array reference")
  for (offset,b) in ([(0,16),(0,255),(1,0),(1,10),(1,13),(1,18),(1,20),(1,255),
                      (8,1),(9,0),(9,1),(9,3),(9,4),(9,255)] : List (Nat × UInt8)) do
    let bad := { c with bytes := bytes.set! (pos+offset) b }
    requireCheck (!(read.run bad).isOk) s!"reference {offset} = {b}"
  for i in [pos:pos+pattern.size] do
    requireCheck (!(read.run { c with limit := i }).isOk) "truncated reference"

private def run : IO Unit := do
  let some path ← IO.getEnv "PSISYNC_OUTPUT_TEST" | throw (IO.userError "Missing output fixture")
  let some vm ← IO.getEnv "PSISYNC_OUTPUT_VM" | throw (IO.userError "Missing output VM")
  let root := System.FilePath.mk path
  let text := fun p => (·.trimAscii.toString) <$> IO.FS.readFile p
  let changed ← text (root / "granted")
  -- Agreement alone would permit this change. The real Build check
  -- must reject the same pair despite matching graphs and manifests.
  requireCheck (modelAgreement (← text (root / "rows")) changed changed
    (← text (root / "control")) (← text vm) 1) "coordinated input grant"
  reference (← IO.FS.readBinFile (root / "published.psi"))

#eval run
end OutputExamples
