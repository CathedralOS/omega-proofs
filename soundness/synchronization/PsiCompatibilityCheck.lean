import PsiCallAdmission
import PsiSiteWire
import PsiLoopAdmission
import PsiServiceAdmission
import PsiCliAdmission
import PsiCliSnapshot
import PsiCliFlock
import PsiCliPreflightCheck
import PsiCliProvider
import PsiReceiver
import PsiStorageProvider
import PsiStorageInstallation
import PsiCliInstallation
import PsiConstructionGraph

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

private def exitLinks (input : Option String) : Option ExitLinks.Links := do
  (← records input).mapM fun row => do
    let [id, requirement] := row | none
    guard (id > 0 && requirement > 0)
    return (id, requirement)

private def parseReport (line : String) :
    Option (Summary × List Nat × List Nat × Option String × List Nat × Hosted.Link.Offers × ExitLinks.Links) := do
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
  let (exits, rest) ← splitField "exits=" rest
  let (catalog, data) ← trailing rest
  guard (data.startsWith "map=")
  let xs ← bytes (data.drop 4).toString
  let r := Summary.mk (← field "rows=" n) (← field "obligations=" count)
    (← field "first_row=" row) (← field "first_tag=" tag)
  guard (!xs.isEmpty && decide (r = summarize xs))
  guard (catalog.isEmpty || xs.contains 111)
  return (r, xs, catalog, layout, slots, offers, ← exitLinks exits)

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

-- The inspector prints a closed, numeric alphabet. Unknown sites are
-- refused before attempting certification, including in dormant blocks.
private def ident (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (0 < n && n < 2^64 && s == toString n)
  return n

private def parseSite (s : String) : Option Control.Site := do
  let tag :: xs := s.splitOn ":" | none
  let ids ← xs.mapM ident
  match tag, ids with
  | "l", [] => return .localOp
  | "c", [id] => return .call id
  | "b", [id] => return .slot id false
  | "x", [id] => return .slot id true
  | "e", [t] => return .access t
  | "j", [e,t] => return .jump e t
  | "q", [e,t,f,u] => return .branch e t f u
  | "s", arms =>
    let mut last := none
    let mut rev := []
    for n in arms do
      match last with
      | none => last := some n
      | some edge =>
        rev := (edge,n) :: rev
        last := none
    guard (last.isNone && !rev.isEmpty)
    return .cases rev.reverse
  | "r", [] => return .ret
  | "u", [] => return .retUnit
  | "a", [] => return .abort
  | _, _ => none

private def parseControl (line : String) : Option (List Control.Description) := do
  let ["psi", "control-v1", records] := line.splitOn " " | none
  (records.splitOn ";").mapM fun item => do
    let header :: blocks := item.splitOn "/" | none
    let [id, entry, decl] := header.splitOn ":" | none
    guard (decl == "0" || decl == "1")
    let parsed ← blocks.mapM fun block => do
      let label :: sites := block.splitOn "," | none
      return Control.BlockData.mk (← ident label) (← sites.mapM parseSite)
    return ⟨← ident id, ← ident entry, decl == "1", parsed⟩

private def parseInstr (s : String) : Option Vm.Instr := do
  let tag :: xs := s.splitOn ":" | none
  let ns ← xs.mapM fun x => do
    let n ← x.toNat?
    guard (n < 2^64 && x == toString n)
    return n
  match tag, ns with
  | "g", [] => return .generic
  | "l", [] => return .localOp
  | "c", [idx] => return .call idx
  | "j", [e,t,i] => return .jump ⟨e,t,i⟩
  | "q", [e,t,i,f,u,j] => return .branch ⟨e,t,i⟩ ⟨f,u,j⟩
  | "r", [] => return .ret
  | "u", [] => return .retUnit
  | _, _ => none

private def parseVm (line : String) : Option (List Vm.Lowered) := do
  let ["psi", "vm-v1", records] := line.splitOn " " | none
  (records.splitOn ";").mapM fun item => do
    let header :: blocks := item.splitOn "/" | none
    let [id, entry] := header.splitOn ":" | none
    let parsed ← blocks.mapM fun block => (block.splitOn ",").mapM parseInstr
    return ⟨← ident id, ← ident entry, parsed⟩

private inductive LocalPackage where
  | calls (src : CallPackage.Bundle)
  | loops (src : CallPackage.Bundle)

-- The host captures the whole package again for each invocation. Read every
-- product source, including dormant definitions. Never follow a file link.
private def packageAt (root : System.FilePath) : IO (Except String LocalPackage) := do
  let path := root / "build.omg"
  if !(← path.pathExists) then return .error "missing-build"
  if (← root.symlinkMetadata).type != .dir || (← path.symlinkMetadata).type != .file then
    return .error "source-kind"
  let build ← IO.FS.readBinFile path
  if !CallPackage.checkBuild build then return .error "build"
  let mut files := #[]
  for p in (← root.walkDir fun d => do return (← d.symlinkMetadata).type == .dir) do
    let kind := (← p.symlinkMetadata).type
    if kind == .dir then continue
    if kind != .file then return .error "source-kind"
    if p == path || p.extension != some "omg" then continue
    let name := String.intercalate "/" (p.components.drop root.components.length)
    let data ← IO.FS.readBinFile p
    files := files.push (name, data)
  let sorted := files.toList.mergeSort fun a b =>
    a.1 == "main.omg" || (b.1 != "main.omg" && decide (a.1 ≤ b.1))
  let src : CallPackage.Bundle := ⟨build, sorted⟩
  if !sorted.all (fun file => (CallSource.parse file.2).isSome) then
    if (LoopAdmission.extract src).isSome then return .ok (.loops src)
    return .error "product"
  if (CallPackage.extract src).isNone then return .error "resolution"
  return .ok (.calls src)

private structure Expected where
  root : Nat
  published : ByteArray
  installed : ByteArray
  control : Option (List Control.Description × List Vm.Lowered)
  source : Option LocalPackage
  serviceBuild : Option ServiceBuild.Project

-- This intermediate comparison checks the typed model only. It cannot
-- authorize a control replay. Retain the inputs to the byte decision.
private structure Compared where
  rows : Nat
  live : Nat → Bool
  installed : Hosted.Installation
  offers : Hosted.Link.Offers
  table : Hosted.Link.Bindings
  declared : ExitLinks.Links
  links : ExitLinks.Links

private def compareGraph (legacy : Bool) (report dispatch : String)
    (image : Option Expected)
    (provider : Option (CliSlots.Profile × ServiceBuild.Project × String × ByteArray) := none) :
    Option Compared := do
  guard (provider.isNone || (!legacy && (image.bind Expected.control).isSome))
  let (_, xs, published, some layout, slots, offers, declared) ← parseReport report | none
  let version :: "dispatch" :: start :: graph :: rest := dispatch.splitOn " " | none
  guard (version == if legacy then "psisync-v6.2" else "psisync-v6.4")
  let (bindings, rest) ← splitField "bindings=" rest
  let table ← (← records bindings).mapM fun row => do
    let [id, kind, fact, target] := row | none
    guard (!legacy || (fact != 11 && fact != 12 && fact != 13))
    return (← key id kind, fact, target)
  let (exits, rest) ← splitField "exits=" rest
  let (catalog, data) ← trailing rest
  let links ← exitLinks exits
  -- Historical report-only comparisons can lack the extension. An
  -- image-backed check requires every public requirement on both sides.
  if image.isSome || !declared.isEmpty || !links.isEmpty then
    let ids := slots.filterMap fun k => if k % 2 == 1 then some (k / 2) else none
    guard (ExitLinks.checkIds ids table declared links)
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
  let target := image.getD ⟨entry, ByteArray.empty, ByteArray.empty, none, none, none⟩
  let installed : Hosted.Installation := ⟨target.installed, entry, bs, catalog⟩
  let request : Hosted.Request := ⟨target.published, target.root⟩
  let selected ← match image with
    | none => do
      -- A report-only comparison never constructs a mandatory launch.
      guard (Hosted.Gate.replay request source offers published table installed live)
      pure installed
    | some _ => do
      let checked ← Mandatory.certify request source offers published table (some installed) live
      match target.control with
      | none => pure checked.val
      | some (code, vm) => do
        let ticket ← Control.issue checked code vm
        guard (ExitLinks.check code table declared links)
        if let some (k,project,platform,identity) := provider then
          match k with
          | .cli kind =>
            guard (CliProvider.review (ms := code) (vm := vm) kind project platform identity ticket).isSome
            guard (CliSlots.audit (.cli kind) table)
          | .storage kind =>
            guard (StorageProvider.review (ms := code) (vm := vm) kind project platform identity ticket).isSome
            guard (CliSlots.audit (.storage kind) table)
        match target.source with
        | some (.calls src) =>
          guard (CallAdmission.issue (ms := code) (vm := vm) src ticket).isSome
        | some (.loops src) =>
          guard (LoopAdmission.check src request offers table code declared links)
        | none => pure ()
        pure ticket.val.val
  guard (Serial.validate xs entry selected.bodies live)
  return ⟨rows.length, live, selected, offers, table, declared, links⟩

-- Unit tests can compare typed graphs with no executable. This pure
-- relation accepts no image, performs no I/O and returns no installation.
def modelAgreement (report first second control lowered : String) (root : Nat) : Bool :=
  let equal : Option Bool := do
    let parsed ← parseControl control
    let vm ← parseVm lowered
    let model : Expected := ⟨root, ByteArray.mk #[1], ByteArray.mk #[1], some (parsed,vm), none, none⟩
    let a ← compareGraph false report first (some model)
    let b ← compareGraph false report second (some model)
    return Hosted.Link.matchesInstallation a.installed b.installed
  equal.getD false

private def validateDispatch (legacy : Bool) (report dispatch : String)
    (image : Option Expected) : Option (Nat × Hosted.Installation) := do
  let graph ← compareGraph legacy report dispatch image
  if let some target := image then
    if let some (code, _) := target.control then
      let q : Hosted.Request := ⟨target.published, target.root⟩
      match target.serviceBuild with
      | some build =>
        guard (ServiceAdmission.check build q graph.offers graph.table code graph.declared graph.links graph.live)
      | none =>
        guard (ExitOrigin.covers q graph.offers graph.table code graph.declared graph.links)
  return (graph.rows, graph.installed)

private def replayFile (legacy : Bool) (report path : String) (expected : Option Expected) :
    IO (Nat × Hosted.Installation) := do
  let facts := (← IO.FS.readFile path).trimAscii.toString
  if report.contains '\n' || facts.contains '\n' then
    throw (IO.userError "Expected one projection and dispatch")
  let some result := validateDispatch legacy report facts expected |
    throw (IO.userError "Unsupported or mismatched dispatch")
  return result

-- Use the same canonical external-local directory as the package manager.
-- The image cannot nominate its own project path or supply a package key.
private def buildAt (path : System.FilePath) : IO (Option ServiceBuild.Project) := do
  if !(← path.pathExists) then return none
  if (← path.symlinkMetadata).type != .file then return none
  let resolved ← IO.FS.realPath path
  let some parent := resolved.parent | return none
  if resolved.fileName != some "build.omg" then return none
  return some ⟨parent.toString, ← IO.FS.readBinFile resolved⟩

private def selection (p : ServiceBuild.Plan) : String :=
  if p.entry != "entry_start" then "entry"
  else match ServiceAdmission.profile p with
    | .exit => "exit"
    | .output => "output"
    | .console => "console"

-- Called only after rejection. No diagnostic can create evidence.
private def serviceRefusal (build : ServiceBuild.Project) (bytes : ByteArray) : String := Id.run do
  let some plan := ServiceBuild.extract build.source | return "unsupported Build"
  if (EntryNames.decode? bytes).isNone then return "invalid entry directory"
  let p := ServiceAdmission.profile plan
  match (ServiceWire.observe p).run ⟨bytes,0,bytes.size,0⟩ with
  | .error why => return why
  | .ok (r,_) =>
    if !decide (build.Bound plan r.entryOwner) then return "wrong project owner"
    if !decide (ServiceWire.Fits p r) then return "unexpected services or boundary declarations"
    if SiteWire.providers? (some p) bytes ≠ some (ServiceWire.expectedProviders p plan.targets) then
      return "wrong executable provider roster"
    return "entry, provider or control disagreement"

private def verifyTargets (kind : CallGraph.Profile) (pub : ByteArray)
    (code : List Control.Description) : IO Unit := do
  unless CallGraph.check kind pub code do
    throw (IO.userError "Unsupported or mismatched Psi call targets")
  unless SiteWire.check kind pub code do
    throw (IO.userError "Unsupported or mismatched Psi machine bodies")

-- Use exactly the installation returned by validateDispatch. Reopening
-- the image here would check a second snapshot of a possibly changed file.
-- The Build plan selects this additional check automatically. Never
-- trust files, paths, names or a source digest supplied by the image.
private def isConstruction (p : ServiceBuild.Plan) : Bool :=
  p.product == "omega_construction"

private def verifyConstruction (build : ServiceBuild.Project) (plan : ServiceBuild.Plan)
    (pub : ByteArray) (code : List Control.Description) : IO String := do
  if !isConstruction plan then return ""
  let dir := System.FilePath.mk build.directory
  let entries ← dir.readDir
  let present := (entries.toList.map (·.fileName)).filter (·.endsWith ".omg")
  unless present.Perm ("build.omg" :: Construction.filenames) do
    throw (IO.userError "Unexpected Construction source inventory")
  let files ← Construction.filenames.mapM fun name => do
    let path := dir / System.FilePath.mk name
    unless (← path.symlinkMetadata).type == .file do
      throw (IO.userError "Expected regular Construction source file")
    pure (name, ← IO.FS.readBinFile path)
  unless Construction.check ⟨build,files⟩ pub code do
    throw (IO.userError "Construction source or blocking graph disagrees with publication")
  return " construction-waits=checked"

private def verifyIdentities (control : Option (List Control.Description × List Vm.Lowered))
    (build : Option ServiceBuild.Project) (pub : ByteArray)
    (copies : List (String × Hosted.Installation)) : IO String := do
  let some (code,_) := control | return ""
  unless Cohort.checkRoster pub (copies.map Prod.snd) do
    throw (IO.userError "Unsupported or mismatched Psi machine directory")
  let retained ← copies.mapM fun (path, installed) => do
    let parent := (System.FilePath.mk path).parent.getD "."
    let record ← try IO.FS.readBinFile (parent / "psi.identity")
                 catch _ => throw (IO.userError "Missing Psi publication identity")
    pure (⟨installed.bytes, record⟩ : Cohort.Retained)
  unless (Cohort.check pub retained).isSome do
    throw (IO.userError "Unsupported or mismatched Psi publication identity")
  let extra ← match build with
    | none => do
      verifyTargets none pub code
      pure ""
    | some project => do
      let some plan := ServiceBuild.extract project.source | throw (IO.userError "Unsupported service Build")
      verifyTargets (some (ServiceAdmission.profile plan)) pub code
      verifyConstruction project plan pub code
  return " directory=checked identity=checked targets=checked control-bytes=checked" ++ extra

-- Keep the profile census stable. A paired workload also needs to know
-- which product the checked Build selects, regardless of its directory.
-- Neither survey can create an admission ticket.
private def serviceRoots (list : String) (products : Bool) : IO Unit := do
  for root in (← IO.FS.readFile list).splitOn "\n" do
    if root.isEmpty then continue
    match ← buildAt (System.FilePath.mk root / "build.omg") with
    | none => IO.println "missing-build"
    | some src =>
      if products && src.source == CliBuild.expected.root then
        let files ← CliBuild.readAt (System.FilePath.mk src.directory) src.source
        unless CliBuild.check files do
          throw (IO.userError "Unreviewed hosted CLI product, entry or host selection")
        IO.println "hosted-cli"
        continue
      match ServiceBuild.extract src.source with
      | none => IO.println "build"
      | some p =>
        let label := if products && isConstruction p then "construction-" else ""
        IO.println (label ++ selection p)

private def retained (base : System.FilePath) : IO Receiver.Snapshot := do
  return ⟨← IO.FS.readBinFile (base / "program.oterm"), ← IO.FS.readBinFile (base / "psi.identity"),
    ← IO.FS.readBinFile (base / "psi.dispatch"), ← IO.FS.readBinFile (base / "psi.vm")⟩

private def recordLine (data : ByteArray) : IO String := do
  let some text := String.fromUTF8? data | throw (IO.userError "Invalid record encoding")
  let line := text.trimAscii.toString
  if line.isEmpty || line.contains '\n' then throw (IO.userError "Expected one record")
  pure line

-- Reporting only. The same retained bytes feed the installation check
-- and the comparison. Receipt files never supply an approved digest.
private def providerReview (root sdk path target image row publication dir : String)
    (receiver : Option (String × String × String) := none) : IO Unit := do
  let some build ← buildAt path | throw (IO.userError "Missing CLI service Build")
  let (k,label) ← match [StorageWire.Kind.metadata,.buffer].find? (fun t => build.source == t.build) with
    | some kind => do
      StorageInstallation.verify root sdk
      pure (CliSlots.Profile.storage kind,kind.product)
    | none => do
      let some kind := [CliWire.Kind.arguments,.stderr].find? (fun t => build.source == t.build) |
        throw (IO.userError "Unreviewed CLI service Build")
      CliInstallation.verify root sdk
      pure (CliSlots.Profile.cli kind,kind.service)
  let base := System.FilePath.mk dir
  let direct ← retained base
  let some code := parseControl (← recordLine (← IO.FS.readBinFile publication)) |
    throw (IO.userError "Unsupported control")
  let some vm := parseVm (← recordLine direct.vm) | throw (IO.userError "Unsupported VM")
  let pub ← IO.FS.readBinFile image
  let snapshot : Expected := ⟨1,pub,direct.image,some (code,vm),none,none⟩
  let some g := compareGraph false (← recordLine (← IO.FS.readBinFile row)) (← recordLine direct.dispatch)
      (some snapshot) (some (k,build,target,direct.identity)) |
    throw (IO.userError "CLI service publication, dispatch or installation disagrees")
  if let some (saved,lock,pin) := receiver then
    if ← (base / "psi.receiver").pathExists then throw (IO.userError "Expected a direct installation")
    let other := System.FilePath.mk saved
    let some digest := bytes pin | throw (IO.userError "Invalid receiver pin")
    let approved := ByteArray.mk (digest.map Nat.toUInt8).toArray
    unless CliLock.check k pub code g.table direct (← retained other) (← IO.FS.readBinFile lock) approved
        (← IO.FS.readBinFile (other / "psi.receiver")) do
      throw (IO.userError "Saved installation, receiver approval or native adapter differs")
    IO.println s!"service={label} receiver-lock=matched direct-saved=identical native-bindings={(CliSlots.slots k).length}"
  IO.println s!"service={label} target={target} sources=checked machines={code.length} rows={g.rows} slots={g.table.length} provider-review=checked execution=unverified"

-- Derive the plan from the image with no retained launch files.
private def cliAdmission (root image host pin : String) : IO Unit := do
  let omega := System.FilePath.mk root
  CliPreflight.rustFlow omega
  let src ← CliBuild.readProject (omega / "source/application")
  let inputs ← CliInputs.read omega
  unless CliInputs.check inputs do throw (IO.userError "Unreviewed CLI provider or execution source")
  let pub ← IO.FS.readBinFile image
  let lock ← IO.FS.readBinFile host
  let approved ← IO.FS.readBinFile pin
  let t ← IO.ofExcept (CliPreflight.issue src pub lock approved)
  CliPreflight.ordinary t
  let rejected ← CliPreflight.controls t inputs
  let some selections := CliSelection.read pub | throw (IO.userError "Missing provider selections")
  let chosen := CliSelection.candidates selections t.program.candidates
  let guestCount := (t.plan.table.filter fun (_,f,_) => f == 2 || f == 3).length
  IO.println s!"cli-providers records={selections.length} linux={(CliSelection.linux selections).length} selected={chosen.length} guest-slots={guestCount}"
  let rows := (t.cert.val.bodies.map (·.rows.length)).sum
  IO.println s!"cli-admission machines={t.program.code.length} active={t.plan.live.size} rows={rows} candidates={t.program.candidates.length} slots={t.plan.table.length} exits={t.links.length} sources={inputs.files.length} rejected={rejected} vm=lazy selector=checked receiver=verified scope=rust-cli-model"

private def cliSnapshot (image row publication dir host pin : String)
    (directDir : Option (String × String) := none) : IO Unit := do
  let base := System.FilePath.mk dir
  let saved ← retained base
  let receipt ← IO.FS.readBinFile (base / "psi.receiver")
  let lock ← IO.FS.readBinFile host
  let approved ← IO.FS.readBinFile pin
  let pub ← IO.FS.readBinFile image
  unless saved.image == pub && approved.size == 32 && saved.identity.size == 66 &&
      receipt == saved.identity ++ approved do
    throw (IO.userError "Saved image or approved receipt differs")
  let some v := CliProduct.layout? pub | throw (IO.userError "Unknown CLI layout")
  if let some (direct,_) := directDir then
    unless v = .hosted do throw (IO.userError "Expected the hosted CLI pair")
    let origin := System.FilePath.mk direct
    if ← (origin / "psi.receiver").pathExists then throw (IO.userError "Expected direct installation")
    unless Receiver.check (← retained origin) saved lock approved receipt do
      throw (IO.userError "CLI direct and saved installations or approved lock differ")
  let some code := parseControl (← recordLine (← IO.FS.readBinFile publication)) |
    throw (IO.userError "Unsupported CLI control")
  let some vm := parseVm (← recordLine saved.vm) | throw (IO.userError "Unsupported CLI VM")
  let snapshot : Expected := ⟨1,pub,saved.image,some (code,vm),none,none⟩
  let some g := compareGraph false (← recordLine (← IO.FS.readBinFile row)) (← recordLine saved.dispatch)
      (some snapshot) | throw (IO.userError "CLI publication, dispatch or VM disagrees")
  let ids := g.installed.bodies.map Serial.Body.id
  unless CliSnapshot.grants code g.live g.table do
    throw (IO.userError "CLI method grants differ from the active calls")
  unless CliFlock.check v pub code g.live g.table g.installed.descriptors do
    throw (IO.userError "CLI lock operation, scalar operands or provider route disagrees")
  unless CliSnapshot.check v pub lock approved receipt saved g.table ids do
    throw (IO.userError "CLI identity, method, storage resolver class or directory disagrees")
  let view : CliRust.View := ⟨g.installed,code,g.offers,g.table,g.declared,g.links⟩
  if let some (_,root) := directDir then
    let omega := System.FilePath.mk root
    CliPreflight.rustFlow omega
    let src ← CliBuild.readProject (omega / "source/application")
    let inputs ← CliInputs.read omega
    let t ← IO.ofExcept (CliPreflight.issue src pub lock approved)
    let proof ← IO.ofExcept (CliSupplies.validate t)
    CliPreflight.services pub t.program proof.supplies
    unless proof.supplies.checked.length == 117 && CliInvocation.prepare view g.live &&
        CliInvocation.receiver t view &&
        CliRust.admit t inputs (some view) do
      throw (IO.userError "CLI pair differs from the independent preflight")
    IO.println s!"cli-pair sources={inputs.files.length} bindings={view.bindings.length} provider-selections=matched preflight=matched receiver=verified scope=rust-cli-model"
  else if v = .hosted && !CliRust.replay pub view then
    throw (IO.userError "CLI body, provider or completion differs from the independent Psi reading")
  let mode := if directDir.isSome then "direct-saved" else "saved"
  let scope := if directDir.isSome then "rust-cli-model" else "unverified"
  IO.println s!"cli-snapshot mode={mode} machines={ids.length} rows={g.rows} slots={g.table.length} methods={CliSnapshot.methods.length} storage={CliRuns.slots.length} numeric={CliNumeric.slots.length} flock=nonwaiting execution={scope}"


def main (args : List String) : IO Unit := do
  if let ["--cli-admission",root,image,host,pin] := args then
    return ← cliAdmission root image host pin
  if let ["--cli-snapshot",image,row,control,dir,lock,pin,direct,omega] := args then
    return ← cliSnapshot image row control dir lock pin (some (direct,omega))
  if let ["--cli-snapshot",image,row,control,dir,lock,pin] := args then
    return ← cliSnapshot image row control dir lock pin
  if let ["--cli-provider-review", root, sdk, path, target, image, row, control, dir, saved, lock, pin] := args then
    return ← providerReview root sdk path target image row control dir (some (saved,lock,pin))
  if let ["--cli-provider-review", root, sdk, path, target, image, row, control, dir] := args then
    return ← providerReview root sdk path target image row control dir
  if let ["--hosted-cli", dir] := args then
    CliBuild.report (← CliBuild.readProject (System.FilePath.mk dir))
    let missing := CliBuild.unavailable.map Prod.snd
    return ← IO.println s!"uncovered-entry-services={missing.length} {String.intercalate "," missing}"
  if let ["--service-roots", list] := args then return ← serviceRoots list false
  if let ["--service-products", list] := args then return ← serviceRoots list true
  if let ["--service-translation", path, root, image, publication] := args then
    let some build ← buildAt path | throw (IO.userError "Missing service Build")
    let some id := ident root | throw (IO.userError "Invalid entry")
    let some code := parseControl (← IO.FS.readFile publication).trimAscii.toString |
      throw (IO.userError "Unsupported control")
    let q : Hosted.Request := ⟨← IO.FS.readBinFile image, id⟩
    let some e := ServiceAdmission.translation build q code |
      throw (IO.userError s!"Service selection and publication disagree ({serviceRefusal build q.bytes})")
    verifyTargets (some e.kind) q.bytes code
    let _ ← verifyConstruction build e.plan q.bytes code
    IO.println s!"service-translation profile={selection e.plan} boundaries={e.wire.declarations.length} machines={code.length}"
    return
  if let ["--call-roots", list] := args then
    for root in (← IO.FS.readFile list).splitOn "\n" do
      if root.isEmpty then continue
      match ← packageAt root with
      | .error reason => IO.println reason
      | .ok (.calls _) => IO.println "candidate"
      | .ok (.loops _) => IO.println "local-loop"
    return
  if let ["--loop-translation", path, root, image, publication] := args then
    let .ok (.loops src) ← packageAt path | throw (IO.userError "Unsupported loop package")
    let some id := ident root | throw (IO.userError "Invalid entry")
    let some code := parseControl (← IO.FS.readFile publication).trimAscii.toString |
      throw (IO.userError "Unsupported control")
    let q : Hosted.Request := ⟨← IO.FS.readBinFile image, id⟩
    let some e := LoopAdmission.translation src q code |
      throw (IO.userError "Loop source and publication disagree")
    verifyTargets none q.bytes code
    IO.println s!"loop-translation states={e.states.length} points={e.relation.length}"
    return
  if let ["--call-translation", path, root, publication] := args then
    let .ok (.calls src) ← packageAt path | throw (IO.userError "Unsupported source package")
    let some id := ident root | throw (IO.userError "Invalid entry")
    let some code := parseControl (← IO.FS.readFile publication).trimAscii.toString |
      throw (IO.userError "Unsupported control")
    let some graph := CallAdmission.translation src id code |
      throw (IO.userError "Source and publication disagree")
    IO.println s!"call-translation machines={graph.length} calls={(graph.flatMap Prod.snd).length}"
    return
  let (serviceBuild, args) ← match args with
    | "--service-build" :: path :: "--control" :: rest => do
      let some src ← buildAt path | throw (IO.userError "Missing service Build")
      pure (some src, "--control" :: rest)
    | "--service-build" :: _ => throw (IO.userError "Service Build requires control and installation")
    | _ => pure (none, args)
  let (source, args) ← match args with
    | "--call-source" :: path :: "--control" :: rest => do
      let .ok (.calls src) ← packageAt path | throw (IO.userError "Unsupported source package")
      pure (some (LocalPackage.calls src), "--control" :: rest)
    | "--loop-source" :: path :: "--control" :: rest => do
      let .ok (.loops src) ← packageAt path | throw (IO.userError "Unsupported loop package")
      pure (some (LocalPackage.loops src), "--control" :: rest)
    | "--call-source" :: _ | "--loop-source" :: _ =>
      throw (IO.userError "Source requires control and installation")
    | _ => pure (none, args)
  let legacy := args.head? == some "--v62"
  let args := if legacy then args.drop 1 else args
  let (control, args) ← match args with
    | "--control" :: path :: manifest :: rest => do
      if legacy || rest.length < 5 then throw (IO.userError "Control requires an installed image")
      let some code := parseControl (← IO.FS.readFile path).trimAscii.toString |
        throw (IO.userError "Unsupported Psi control instruction")
      let some vm := parseVm (← IO.FS.readFile manifest).trimAscii.toString |
        throw (IO.userError "Malformed Psi VM translation")
      pure (some (code, vm), rest)
    | _ => pure (none, args)
  let origin := match control with
    | some (code, _) => if (ExitLinks.ids code).isEmpty then " boundary-table=empty" else " exit-bytes=checked"
    | none => ""
  let suffix := (if serviceBuild.isSome then " service-build=checked" else "") ++ origin ++
    (match source with
     | some (.calls _) => " source=checked control=checked"
     | some (.loops _) => " loop-source=checked control=checked"
     | none => if control.isSome then " control=checked" else "")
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
      let (n, first) ← replayFile legacy report bindings (some ⟨id, before, ← IO.FS.readBinFile installed, control, source, serviceBuild⟩)
      match rest with
      | [] =>
        let mark ← verifyIdentities control serviceBuild before [(installed, first)]
        IO.println s!"serial-installation rows={n}{mark}{suffix}"
      | [second, image] =>
        let (_, after) ← replayFile legacy report second (some ⟨id, before, ← IO.FS.readBinFile image, control, source, serviceBuild⟩)
        unless Hosted.Link.matchesInstallation first after do
          throw (IO.userError "Different installed provider graph")
        let mark ← verifyIdentities control serviceBuild before [(installed, first), (image, after)]
        IO.println s!"serial-pair rows={n}{mark}{suffix}"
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
