import PsiCompilerSafety
import PsiGuardInventory

open Omega.Synchronization.Compiler
open Omega.Synchronization.Psi.GuardInventory (tokenize)

-- Only the actual compiler can report success. The looser diagnostic
-- tokenizer below groups *rejections* by the first incompatible declaration.
private def sourceGroup (src : ByteArray) : String := Id.run do
  let p : OmegaProgram := ⟨src, ⟨Array.replicate 16 0⟩⟩
  if let some plan := elaborate p then
    if let some e := compile p plan.image then
      if (run e).isSome then return "certified-v6"
    return "translation-or-admission"
  if src.size > 16384 then return "source-size"
  let some s := String.fromUTF8? src | return "encoding"
  let some ts := tokenize s | return "lexical"
  let some expected := tokenize (render [.direct]) | return "grammar"
  let mut rest := ts
  -- The profile starts with exactly two declared imports. A missing
  -- prelude is classified by the actual top-level form encountered.
  for _ in [:2] do
    let clause := rest.takeWhile (· != ";")
    let consumed := ts.length - rest.length
    if rest.head? != some "use" then
      return match rest.head? with
        | some "machine" => "machine-before-prelude"
        | some "data" => "data-before-prelude"
        | some "public" => "public-before-prelude"
        | some "const" => "const-before-prelude"
        | none => "missing-declaration"
        | _ => "other-declaration"
    if clause != ((expected.drop consumed).takeWhile (· != ";")) then
      return if consumed == 0 then "first-import" else "second-import"
    rest := rest.drop (clause.length + 1)
  if rest.head? == some "use" then return "additional-import"
  if !(["data", "Cell", "{", "value", ":", "AtomicBool", ";", "}"].isPrefixOf rest) then
    return "cell-declaration"
  return "entry-or-body"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected source manifest")
  for name in (← IO.FS.readFile file).splitOn "\n" do
    if !name.isEmpty then IO.println (sourceGroup (← IO.FS.readBinFile name))
