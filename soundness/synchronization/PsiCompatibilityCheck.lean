import PsiHostedAdmission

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

private def parseReport (line : String) : Option (Summary × List Nat) := do
  let ["psisync-v6.1", "report", n, count, row, tag, data] :=
    ((line.splitOn " scope=").headD "").splitOn " " | none
  guard (data.startsWith "map=")
  let xs ← bytes (data.drop 4).toString
  let r := Summary.mk (← field "rows=" n) (← field "obligations=" count)
    (← field "first_row=" row) (← field "first_tag=" tag)
  guard (!xs.isEmpty && decide (r = summarize xs))
  return (r, xs)

private def validate (line : String) : Option String := do
  let (r, xs) ← parseReport line
  if check r xs then
    guard (Serial.accepts xs (Serial.neutralRows xs))
    return "no-projected-effects"
  return s!"obligation-{r.firstTag}"

-- Each segment starts at a zero-based row offset. No overlap, gaps,
-- empty segments or duplicate machine IDs. The first offset must be zero.
private def bodies (graph : String) (rows : Array Serial.Row) : Option (List Serial.Body) := do
  guard (graph.startsWith "graph=")
  let mut stop := rows.size
  let mut seen : Std.HashSet Nat := {}
  let mut bs := []
  for item in ((graph.drop 6).toString.splitOn ",").reverse do
    let id :: first :: calls ← (item.splitOn ":").mapM String.toNat? | none
    guard (id != 0 && !seen.contains id && first < stop)
    seen := seen.insert id
    bs := Serial.Body.mk id calls (rows.extract first stop).toList :: bs
    stop := first
  guard (stop == 0)
  return bs

-- Only a proposal. Even if the search were to miss a caller, validate
-- independently checks that every successor of a live body is live.
private def closure (entry : Nat) (bs : List Serial.Body) : Std.HashSet Nat := Id.run do
  let mut edges : Std.HashMap Nat (List Nat) := {}
  let mut fuel := 1
  for b in bs do
    edges := edges.insert b.id b.calls
    fuel := fuel + b.calls.length
  let mut live : Std.HashSet Nat := {}
  let mut todo := [entry]
  for _ in [:fuel] do
    let id :: rest := todo | break
    todo := rest
    if !live.contains id then
      live := live.insert id
      todo := edges.getD id [] ++ todo
  return live

private structure Expected where
  root : Nat
  published : ByteArray
  installed : ByteArray

private def validateDispatch (report dispatch : String) (image : Option Expected) : Option Nat := do
  let (_, xs) ← parseReport report
  let ["psisync-v6.2", "dispatch", start, graph, data] := dispatch.splitOn " " | none
  let entry ← field "entry=" start
  guard (data.startsWith "pairs=")
  let raw ← bytes (data.drop 6).toString
  let mut tag : Option Nat := none
  let mut rev := []
  for b in raw do
    match tag with
    | none => tag := some b
    | some t =>
      rev := (t, b) :: rev
      tag := none
  guard tag.isNone
  let rows := rev.reverse
  let bs ← bodies graph rows.toArray
  let reached := closure entry bs
  let computed := bs.any fun b => reached.contains b.id && b.rows.any (fun r => decide (r = (111,10)))
  let live := fun id => computed || reached.contains id
  match image with
  | none => guard (Hosted.checkRows Hosted.reviewed entry bs live)
  | some target =>
    guard (target.root == entry)
    let _ ← Hosted.prepare Hosted.reviewed target.published
      ⟨target.installed, entry, bs⟩ live
  guard (Serial.validate xs entry bs live)
  return rows.length

def main (args : List String) : IO Unit := do
  if let file :: bindings :: extra := args then
    let expected ← match extra with
      | [] => pure none
      | [root, published, installed] => do
        let some id := root.toNat? | throw (IO.userError "Invalid selected entry")
        let before ← IO.FS.readBinFile published
        let after ← IO.FS.readBinFile installed
        if before.isEmpty then throw (IO.userError "Missing executable")
        pure (some (Expected.mk id before after))
      | _ => throw (IO.userError "Expected projection, dispatch and optional entry and images")
    let report := (← IO.FS.readFile file).trimAscii.toString
    let facts := (← IO.FS.readFile bindings).trimAscii.toString
    if report.contains '\n' || facts.contains '\n' then
      throw (IO.userError "Expected one projection and dispatch")
    let some n := validateDispatch report facts expected |
      throw (IO.userError "Unsupported or mismatched dispatch")
    let result := if expected.isSome then "serial-installation" else "serial-projection"
    IO.println s!"{result} rows={n}"
    return
  let [file] := args | throw (IO.userError "Expected projection manifest")
  let mut results := #[]
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let some group := validate line | throw (IO.userError "Incomplete or inconsistent report")
    results := results.push group
  if results.isEmpty then throw (IO.userError "Empty compatibility input")
  for result in results do IO.println result
