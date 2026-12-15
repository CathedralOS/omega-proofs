import PsiCertified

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

-- Preserve descriptor ordinals and repeated selections. A legacy report
-- can be counted without a table, but cannot authorize a computed call.
private def trailing : List String → Option (List Nat × String)
  | [data] => some ([], data)
  | [table, data] => do
    guard (table.startsWith "catalog=")
    let ids ← ((table.drop 8).toString.splitOn ",").mapM fun token => do
      let n ← token.toNat?
      guard (n != 0 && toString n == token)
      return n
    guard (!ids.isEmpty)
    return (ids, data)
  | _ => none

private def splitField (key : String) (xs : List String) : Option (Option String × List String) := do
  if let x :: tail := xs then
    if x.startsWith key then
      let field := (x.drop key.length).toString
      guard (!field.isEmpty)
      return (some field, tail)
  return (none, xs)

private def records (field : Option String) : Option (List (List Nat)) := do
  let some raw := field | return []
  (raw.splitOn ",").mapM fun item => (item.splitOn ":").mapM fun token => do
    let n ← token.toNat?
    guard (toString n == token && n < 2^64)
    return n

private def key (id kind : Nat) : Option Nat := do
  guard (id != 0 && kind < 2)
  return 2 * id + kind

private def parseReport (line : String) :
    Option (Summary × List Nat × List Nat × Option String × List Nat × Hosted.Link.Offers) := do
  let "psisync-v6.1" :: "report" :: n :: count :: row :: tag :: rest :=
    ((line.splitOn " scope=").headD "").splitOn " " | none
  let (layout, rest) ← splitField "layout=" rest
  let (slots, rest) ← splitField "slots=" rest
  let slots ← (← records slots).mapM fun row => do
    let [id, kind] := row | none
    key id kind
  let (offers, rest) ← splitField "offers=" rest
  let offers ← (← records offers).mapM fun row => do
    let [id, target] := row | none
    guard (id != 0 && target != 0)
    return (id, target)
  guard (offers.isEmpty || !slots.isEmpty)
  let (catalog, data) ← trailing rest
  guard (data.startsWith "map=")
  let xs ← bytes (data.drop 4).toString
  let r := Summary.mk (← field "rows=" n) (← field "obligations=" count)
    (← field "first_row=" row) (← field "first_tag=" tag)
  guard (!xs.isEmpty && decide (r = summarize xs))
  guard (catalog.isEmpty || xs.contains 111)
  return (r, xs, catalog, layout, slots, offers)

private def validate (line : String) : Option String := do
  let (r, xs, _) ← parseReport line
  if check r xs then
    guard (Serial.accepts xs (Serial.neutralRows xs))
    return "no-projected-effects"
  return s!"obligation-{r.firstTag}"

-- Each segment starts at a zero-based row offset. No overlap, gaps,
-- empty segments or duplicate machine IDs. The first offset must be zero.
private def bodies (catalog : Std.HashSet Nat) (graph : String) (rows : Array Serial.Row) : Option (List Serial.Body) := do
  guard (graph.startsWith "graph=")
  let mut stop := rows.size
  let mut seen : Std.HashSet Nat := {}
  let mut bs := []
  for item in ((graph.drop 6).toString.splitOn ",").reverse do
    let id :: first :: calls ← (item.splitOn ":").mapM String.toNat? | none
    guard (id != 0 && !seen.contains id && first < stop)
    seen := seen.insert id
    bs := Serial.Body.mk id calls (rows.extract first stop).toList (catalog.contains id) :: bs
    stop := first
  guard (stop == 0)
  return bs

-- Only a proposal. Even if the search were to miss a caller, validate
-- independently checks that every successor of a live body is live.
private def closure (roots : List Nat) (bs : List Serial.Body) : Std.HashSet Nat := Id.run do
  let mut edges : Std.HashMap Nat (List Nat) := {}
  let mut fuel := roots.length
  for b in bs do
    edges := edges.insert b.id b.calls
    fuel := fuel + b.calls.length
  let mut live : Std.HashSet Nat := {}
  let mut todo := roots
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

private def validateDispatch (legacy : Bool) (report dispatch : String) (image : Option Expected) : Option (Nat × Hosted.Installation) := do
  let (_, xs, published, some layout, slots, offers) ← parseReport report | none
  let version :: "dispatch" :: start :: graph :: rest := dispatch.splitOn " " | none
  guard (version == if legacy then "psisync-v6.2" else "psisync-v6.4")
  let (bindings, rest) ← splitField "bindings=" rest
  let table ← (← records bindings).mapM fun row => do
    let [id, kind, fact, target] := row | none
    guard (!legacy || (fact != 11 && fact != 12 && fact != 13))
    return (← key id kind, fact, target)
  let (catalog, data) ← trailing rest
  guard (!legacy || !xs.contains 127)
  guard (xs.contains 111 == !catalog.isEmpty)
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
  let candidates := Std.HashSet.ofList catalog
  let mut remaining := slots
  let mut rawRows := #[]
  for t in xs do
    if t == 38 then
      let k :: rest := remaining | none
      remaining := rest
      rawRows := rawRows.push (t,k)
    else
      rawRows := rawRows.push (t,0)
  guard remaining.isEmpty
  let source ← bodies candidates ("graph=" ++ layout) rawRows
  let bs ← bodies candidates graph rows.toArray
  let reached := closure [entry] bs
  let indirect := bs.any fun b => reached.contains b.id && Serial.computed b
  let active := if indirect then closure (entry :: catalog) bs else reached
  let live := active.contains
  let target := image.getD ⟨entry, ByteArray.empty, ByteArray.empty⟩
  let installed : Hosted.Installation := ⟨target.installed, entry, bs, catalog⟩
  let request : Hosted.Request := ⟨target.published, target.root⟩
  let selected ← match image with
    | none => do
      -- A report-only comparison never constructs a mandatory launch.
      guard (Hosted.Gate.replay request source offers published table installed live)
      pure installed
    | some _ => do
      let checked ← Mandatory.certify request source offers published table (some installed) live
      pure checked.val
  guard (Serial.validate xs entry selected.bodies live)
  return (rows.length, selected)

private def replayFile (legacy : Bool) (report path : String) (expected : Option Expected) :
    IO (Nat × Hosted.Installation) := do
  let facts := (← IO.FS.readFile path).trimAscii.toString
  if report.contains '\n' || facts.contains '\n' then
    throw (IO.userError "Expected one projection and dispatch")
  let some result := validateDispatch legacy report facts expected |
    throw (IO.userError "Unsupported or mismatched dispatch")
  return result

def main (args : List String) : IO Unit := do
  let legacy := args.head? == some "--v62"
  let args := if legacy then args.drop 1 else args
  if let file :: bindings :: extra := args then
    let report := (← IO.FS.readFile file).trimAscii.toString
    match extra with
    | [] =>
      let (n, _) ← replayFile legacy report bindings none
      IO.println s!"serial-projection rows={n}"
    | root :: published :: installed :: rest =>
      let some id := root.toNat? | throw (IO.userError "Invalid selected entry")
      let before ← IO.FS.readBinFile published
      if before.isEmpty then throw (IO.userError "Missing executable")
      let (n, first) ← replayFile legacy report bindings (some ⟨id, before, ← IO.FS.readBinFile installed⟩)
      match rest with
      | [] => IO.println s!"serial-installation rows={n}"
      | [second, image] =>
        let (_, after) ← replayFile legacy report second (some ⟨id, before, ← IO.FS.readBinFile image⟩)
        unless Hosted.Link.matchesInstallation first after do
          throw (IO.userError "Different installed provider graph")
        IO.println s!"serial-pair rows={n}"
      | _ => throw (IO.userError "Expected another dispatch and installed image")
    | _ => throw (IO.userError "Expected projection, dispatch and optional entry and images")
    return
  let [file] := args | throw (IO.userError "Expected projection manifest")
  let mut results := #[]
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let some group := validate line | throw (IO.userError "Incomplete or inconsistent report")
    results := results.push group
  if results.isEmpty then throw (IO.userError "Empty compatibility input")
  for result in results do IO.println result
