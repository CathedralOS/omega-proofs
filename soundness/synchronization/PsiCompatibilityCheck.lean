import PsiCompatibility

open Omega.Synchronization.Compiler
open Omega.Synchronization.Compiler.Compatibility

private def nibble (c : Char) : Option Nat := do
  if c.isDigit then return c.toNat - '0'.toNat
  guard ('a' ≤ c && c ≤ 'f')
  return c.toNat - 'a'.toNat + 10

private def bytes (s : String) : Option (List Nat) := do
  let mut high : Option Nat := none
  let mut rev := []
  for c in s.toList do
    let n ← nibble c
    match high with
    | none => high := some n
    | some a =>
      rev := (16 * a + n) :: rev
      high := none
  guard high.isNone
  return rev.reverse

private def field (key value : String) : Option Nat := do
  guard (value.startsWith key)
  (value.drop key.length).toString.toNat?

private def validate (line : String) : Option String := do
  let ["psisync-v6.1", "report", n, count, row, tag, data] :=
    ((line.splitOn " scope=").headD "").splitOn " " | none
  guard (data.startsWith "map=")
  let xs ← bytes (data.drop 4).toString
  let r := Summary.mk (← field "rows=" n) (← field "obligations=" count)
    (← field "first_row=" row) (← field "first_tag=" tag)
  guard (!xs.isEmpty && decide (r = summarize xs))
  if check r xs then return "no-projected-effects"
  return s!"obligation-{r.firstTag}"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected projection manifest")
  let mut results := #[]
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let some group := validate line | throw (IO.userError "Incomplete or inconsistent report")
    results := results.push group
  if results.isEmpty then throw (IO.userError "Empty compatibility input")
  for result in results do IO.println result
