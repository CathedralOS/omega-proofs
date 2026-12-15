import PsiConstructionAdapter
open Omega.Synchronization.Compiler.Construction.Adapter

def main (args : List String) : IO Unit := do
  let [system,abi] := args | throw (IO.userError "Expected provider Build and Rust descriptor ABI")
  let build ← IO.FS.readBinFile system
  let rust ← IO.FS.readBinFile abi
  unless check build rust do throw (IO.userError "Unreviewed console provider or Linux selector")
  let some text := String.fromUTF8? rust | throw (IO.userError "Invalid Rust source")
  for other in ([⟨1,0⟩,⟨0,0⟩,⟨1,1⟩,⟨0,63⟩,⟨64,1⟩] : List Numbers) do
    let changed := (text.replace linux.selector other.selector).toUTF8
    unless fragment changed = some other.selector do throw (IO.userError "Missing Rust substitution")
    if check other.provider rust || check build changed || check other.provider changed then
      throw (IO.userError s!"Accepted a substituted descriptor table {repr other}")
  let duplicate := (text ++ text).toUTF8
  let fallback := (text.replace "_ => return None," "_ => DescriptorOperation::Read,").toUTF8
  if check (build.push 32) rust || check build duplicate || check build fallback then
    throw (IO.userError "Accepted changed Build, duplicate selector or unknown-operation fallback")
  IO.println "Construction console binding and Rust selector checked. Refused 18 substitutions."
