import PsiConstructionAdmission
import PsiConstructionSeparation

open Omega.Synchronization.Compiler
open Omega.Synchronization.Compiler.Construction

private def parserCases : IO Unit := do
  let text := "machine top() blocks? { blocks? read(); blocks? read(); " ++
    "machine deep() blocks? { blocks? |x|::Y::z(1); } }"
  let expected : List WaitDecl := [⟨"test.omg","top",["read","read"]⟩,
    ⟨"test.omg","top::deep",["x::Y::z"]⟩]
  unless extract "test.omg" text.toUTF8 = some expected do
    throw (IO.userError "Lost nesting or repeated call")
  let quoted := "machine ok() { \"blocks? f() // suspends\" } // blocks? f()"
  unless extract "test.omg" quoted.toUTF8 = some [] do throw (IO.userError "Spurious mark")
  for bad in ["machine a() { blocks? f(); }", "machine a() blocks? { blocks?; }",
      "machine a() blocks? { machine b() { blocks? f(); } }",
      "machine a() blocks? { blocks? f(blocks? h()); }", "machine a() suspends? {}",
      "machine a() blocks? { blocks? |x|::(); }", "machine a() { await f(); }",
      "machine a() blocks? {} machine a() blocks? {}", "machine a() { /* blocks? */ }",
      "machine a() blocks? { blocks? f(]; }", "machine a() blocks? { blocks? f();"] do
    if (extract "test.omg" bad.toUTF8).isSome then throw (IO.userError s!"Accepted {bad}")

private def insert (m : Control.Description) (s : Control.Site) :=
  {m with blocks := m.blocks.modify 0 fun b => {b with sites := s :: b.sites}}

private def graphCases (ds : List WaitDecl) (pub : ByteArray) : IO Unit := do
  let some ms := SiteWire.decode? (some .console) pub | throw (IO.userError "Missing instructions")
  let some (frame,ws) := audit? pub | throw (IO.userError "Missing names")
  let some gs := cycles ws | throw (IO.userError "Missing groups")
  unless graph ds ws ms && slotOwners pub frame ms do throw (IO.userError "Expected Construction graph")
  -- Give the neutral receiver its most favourable flags and sufficient
  -- row capacity. Neither flag changes the actual effects in the image.
  let rows := tags ms
  let report := Compatibility.summarize rows
  unless rows.contains 38 && rows.contains 121 do
    throw (IO.userError "Missing boundary operation or may-block declaration")
  if Mandatory.selfHost true false rows || LocalPsi.scanOK rows.length true false rows then
    throw (IO.userError "Construction accepted by a neutral receiver")
  let plain := List.replicate rows.length 0
  unless Mandatory.selfHost true false plain && LocalPsi.scanOK rows.length true false plain do
    throw (IO.userError "Unexpected refusal of a neutral projection")
  IO.println s!"Construction self-host neutral refusal rows={rows.length} obligations={report.obligations}"
  let some word := appId ws "input_reader.omg::read_word" | throw (IO.userError "Missing word")
  let some raw := providerId ws "LinuxX86ConsoleRaw::read" | throw (IO.userError "Missing read")
  let some dormant := providerId ws "linux_x86_console_read_stdin_bytes::read_once" |
    throw (IO.userError "Missing slice")
  let some clear := ms.find? (fun m => !m.declaration) | throw (IO.userError "Missing unmarked")
  let mutate := fun (id : Nat) (f : Control.Description → Control.Description) =>
    ms.map fun m => if m.id == id then f m else m
  let replace := fun id (s : Control.Site) (t : Control.Site) =>
    mutate id (fun m => {m with blocks := m.blocks.map fun b =>
      {b with sites := b.sites.map fun x => if x = s then t else x}})
  let some input := appId ws "input_reader.omg::read_input" | throw (IO.userError "Missing reader")
  for bad in [ms.tail, mutate 1 (fun m => {m with declaration := false}),
      mutate clear.id (insert · (.call word)), mutate clear.id (insert · (.slot 4 false)),
      mutate clear.id (insert · (.access 73)), mutate clear.id (insert · (.slot 14 false)),
      mutate 1 (insert · (.call input)), replace 1 (.call input) (.call word),
      replace raw (.slot 10 false) (.slot 11 false), replace dormant (.slot 12 false) (.slot 10 false)] do
    if graph ds ws bad then throw (IO.userError "Accepted altered control")
  -- The marker graph does not by itself see writes or exits.
  for bad in [mutate clear.id (insert · (.slot 5 false)),
      mutate clear.id (insert · (.slot 8 true)), mutate clear.id (insert · (.slot 11 false)),
      replace raw (.slot 10 false) (.slot 11 false)] do
    if slotOwners pub frame bad then throw (IO.userError "Accepted displaced console operation")
  for g in gs do
    for id in g do
      let wrong := mutate id fun m => {m with blocks := m.blocks.modify 0 fun b =>
        {b with sites := [.jump 1 1]}}
      if graph ds ws wrong then throw (IO.userError "Accepted redirected entry")
    let missing := ms.map fun m => if g.contains m.id then
        {m with blocks := m.blocks.map fun b => {b with sites := b.sites.map fun s =>
          if (TailGroup.transfer g s).isSome then .retUnit else s}}
      else m
    if graph ds ws missing then throw (IO.userError "Accepted broken cycle")
  let extra := ds.map fun d => if d.path == "input_reader.omg::read_word" then
      {d with calls := d.calls.tail}
    else d
  if graph extra ws ms || graph ds ws.tail ms || graph ds (ws ++ ws) ms then
    throw (IO.userError "Accepted dropped call or changed owner list")
  IO.println "Construction graph and rejection controls passed"

def main (args : List String) : IO Unit := do
  parserCases
  let path :: rest := args | throw (IO.userError "Expected Construction directory")
  let dir := System.FilePath.mk path
  let files ← filenames.mapM fun name => do
    pure (name,← IO.FS.readBinFile (dir / System.FilePath.mk name))
  let p : Project := ⟨⟨path,← IO.FS.readBinFile (dir / "build.omg")⟩,files⟩
  let some ds := reviewProject p | throw (IO.userError "Unreviewed Construction source")
  let changed := files.map fun f =>
    if f.1 == "main.omg" then (f.1, f.2.push 32) else f
  if (reviewProject {p with files := changed}).isSome then
    throw (IO.userError "Accepted stale source")
  IO.println s!"Construction source checked {ds.length} declarations {(ds.flatMap WaitDecl.calls).length} calls"
  match rest with
  | [] => pure ()
  | [image] => graphCases ds (← IO.FS.readBinFile image)
  | _ => throw (IO.userError "Unexpected Construction checker arguments")
