import PsiCliSnapshot
import PsiCliFlock

open Omega.Synchronization.Compiler

private def storageControls (v : CliProduct.Layout) (pub : ByteArray) : IO Unit := do
  let some spans := CliProduct.names? v pub | throw (IO.userError "Missing declaration names")
  let table := CliRuns.slots.map fun s => (2*s.id,12,0)
  unless CliRuns.installed table do throw (IO.userError "Invalid local model")
  let mut rejected := 0
  for original in CliRuns.slots do
    let s := v.runSlot original
    let other := if s.action == .retirePlain then CliRuns.Action.retireBytes else .retirePlain
    let wrong := [{s with id := s.id+1},{s with pos := s.pos+1},
      {s with placement := s.placement+1},{s with element := s.element+1},{s with action := other}]
    if wrong.any (CliRuns.matchesSlot pub spans) then
      throw (IO.userError "Wrong sealed Run specialization accepted")
    let row := (2*s.id,12,0)
    let rest := table.erase row
    let bad := [rest, row::table, (2*s.id,253,0)::rest, (2*s.id,2,1)::rest,
      (2*s.id+1,12,0)::rest,(2*s.id,12,1)::rest,(2*s.id,4,0)::rest]
    if bad.any CliRuns.installed then throw (IO.userError "Incorrect Run installation accepted")
    rejected := rejected + wrong.length + bad.length
  IO.println s!"cli-run-declarations={CliRuns.slots.length} rejected={rejected} dispatch-controls=model"

private def grantControls : IO Unit := do
  let absent := CliSnapshot.methods.map fun m => (2*m.1,253,0)
  let live := fun n : Nat => n == 1
  let mut rejected := 0
  unless CliSnapshot.grants [] live absent do throw (IO.userError "Invalid dormant model")
  for (id,fact) in CliSnapshot.methods do
    let used := Control.Site.slot id false
    let dormant : List Control.Description :=
      [⟨1,1,false,[⟨1,[.slot id true]⟩]⟩, ⟨2,1,false,[⟨1,[used]⟩]⟩]
    let active := Control.Description.mk 1 1 false [⟨1,[used,used]⟩] :: dormant.drop 1
    let enabled := (2*id,if fact == 253 then 4 else fact,0) :: absent.erase (2*id,253,0)
    unless CliSnapshot.grants dormant live absent &&
        CliSnapshot.grants active live enabled == (fact != 253) do
      throw (IO.userError "Wrong classification of active or dormant call")
    if CliSnapshot.grants dormant live enabled || CliSnapshot.grants active live absent then
      throw (IO.userError "Granted an unused method or admitted a live absence")
    rejected := rejected + 2
  IO.println s!"cli-grants={CliSnapshot.methods.length} rejected={rejected} dispatch-controls=model"

private def dispatchControls (v : CliProduct.Layout) (pub : ByteArray) : IO Unit := do
  let some directory := CliSnapshot.directory? v pub |
    throw (IO.userError "Incomplete published machine directory")
  let localRows := CliRuns.slots.map fun s => (2*s.id,12,0)
  let table := localRows ++ (CliSnapshot.methods.map fun m => (2*m.1,m.2,0)) ++ CliNumeric.rows
  unless CliSnapshot.dispatch table do throw (IO.userError "Invalid CLI dispatch model")
  let mut rejected := 0
  for (id,fact) in CliSnapshot.methods do
    let key := 2*id
    let row := (key,fact,0)
    let rest := table.erase row
    let changed := if fact == 4 then 11 else 4
    let bad := [rest,row::table,(key,changed,0)::rest,(key,2,1)::rest,
      (key,12,0)::rest,(key+1,5,0)::rest]
    if bad.any CliSnapshot.dispatch then throw (IO.userError "Accepted substituted CLI method")
    rejected := rejected + bad.length
  if [4,6,12].any (fun extra => CliSnapshot.dispatch ((2*462,extra,0)::table)) then
    throw (IO.userError "Accepted additional external adapter")
  IO.println s!"cli-machines={directory.names.length} methods={CliSnapshot.methods.length} rejected={rejected+3} dispatch-controls=model"

private def flockControls (v : CliProduct.Layout) (pub : ByteArray) : IO Unit := do
  let some (6,code) := CliFlock.decode v pub | throw (IO.userError "Expected the CLI lock chain")
  let r := CliFlock.route v
  let t := [(2*143,2,302),(2*327,4,0)]
  let test := fun bytes ms live table catalog => CliFlock.check v bytes ms live table catalog
  let active := fun _ : Nat => true
  unless test pub code active t [] do throw (IO.userError "Missing nonblocking lock")
  -- Change the signed immediate, its high word, its type and the actual
  -- value IDs. The three forwarders have different operation headers.
  let changes : List (Nat × UInt8) :=
    [(r.callerPos+598,1),(r.callerPos+598,2),(r.callerPos+598,4),
     (r.callerPos+606,1),(r.callerPos+597,2),
     (r.callerPos+659,3),(r.callerPos+667,2),
     (r.providerPos+141,1),(r.firstPos+149,1),(r.secondPos+141,1)]
  for (pos,byte) in changes do
    if pub[pos]? == some byte || test (pub.set! pos byte) code active t [] then
      throw (IO.userError s!"Accepted altered scalar at {pos}")
  let extra := fun op => Control.Description.mk 1 1 false [⟨1,[op]⟩] :: code
  let other := (2*144,2,r.second) :: t
  let bad := [test pub code (fun id => id != r.caller) t [],
    test pub code active t [r.second],
    test pub code active [(2*143,2,r.first),(2*327,4,0)] [],
    test pub code active [(2*143,2,302),(2*327,253,0)] [],
    test pub (extra (.call 302)) active t [],
    test pub (extra (.slot 327 false)) active t [],
    test pub (extra (.slot 143 true)) active t [],
    test pub (extra (.slot 144 false)) active other []]
  if bad.contains true then throw (IO.userError "Accepted a second route to the lock")
  IO.println s!"cli-flock=6 rejected={changes.length + bad.length} dispatch-controls=model"

private def numericControls (v : CliProduct.Layout) (pub : ByteArray) : IO Unit := do
  let some spans := CliProduct.names? v pub | throw (IO.userError "Missing numeric identities")
  let rows := CliNumeric.rows
  unless CliNumeric.check v pub spans rows do throw (IO.userError "Invalid numeric declarations")
  let mut rejected := 0
  for s in CliNumeric.slots do
    let op := s.op
    let changed := [{op with name := "other"}, {op with arity := op.arity+1},
      {op with wide := !op.wide}, {op with encoding := op.encoding.set 0 255}]
    let wrong := [{s with id := s.id+1}, {s with offset := s.offset+1}] ++
      changed.map (fun other => {s with op := other})
    if wrong.any (CliNumeric.matchesSlot v pub spans) then
      throw (IO.userError "Substituted numeric signature or intrinsic")
    let row := (2*s.id,6,0)
    let rest := rows.erase row
    let bad := [rest, row::rows, (2*s.id+1,6,0)::rest, (2*s.id,6,1)::rest,
      (2*s.id,253,0)::rest, (2*s.id,12,0)::rows]
    if bad.any (fun t => decide (CliNumeric.selected t = rows)) then
      throw (IO.userError "Incorrect numeric installation")
    rejected := rejected + wrong.length + bad.length
  IO.println s!"cli-numeric={rows.length} rejected={rejected} dispatch-controls=model"

-- Diagnostic only. No provider or execution capability is issued here.
def main (args : List String) : IO Unit := do
  let [image,host,pin] := args |
    throw (IO.userError "Expected publication, receiver lock and independent BLAKE3 pin")
  let pub ← IO.FS.readBinFile image
  let lock ← IO.FS.readBinFile host
  let approved ← IO.FS.readBinFile pin
  let some v := CliProduct.layout? pub | throw (IO.userError "Unknown CLI layout")
  unless CliProduct.review v pub lock approved do
    throw (IO.userError "Unreviewed publication or installed Linux adapter inventory")
  storageControls v pub
  dispatchControls v pub
  grantControls
  flockControls v pub
  numericControls v pub
  let some (reqs,_) := CliProduct.decode? v pub | throw (IO.userError "Unsupported requirements")
  let some rows := CliLock.decode lock | throw (IO.userError "Unsupported receiver")
  let mut checks := 0
  for s in CliProduct.slots do
    let some req := reqs[s.1-1]? | throw (IO.userError "Missing declaration")
    let bad := [reqs.set (s.1-1) ("",req.2), reqs.set (s.1-1) (req.1,"")]
    if bad.any (fun forged => CliLock.bindsFor CliProduct.supplier rows forged s) ||
        CliLock.binds rows reqs s then
      throw (IO.userError "Accepted changed schema, name or receiver profile")
    checks := checks + 3
  let shared := CliProduct.coordinates.filterMap (fun id => reqs[id-1]?.map Prod.fst)
  unless CliProduct.classify rows reqs shared.toArray do throw (IO.userError "Wrong intersection")
  for (id,_,_,_) in CliProduct.other do
    let some req := reqs[id-1]? | throw (IO.userError "Missing non-entry or mapped declaration")
    let changed := rows.map fun r => if r.requirement == req.1 then { r with locator := .syscall 257 } else r
    if CliProduct.classify changed reqs shared.toArray ||
        CliProduct.classify rows reqs (shared.erase req.1).toArray ||
        CliProduct.methods.any (fun m => CliLock.bindsFor CliProduct.supplier rows reqs (id,m)) then
      throw (IO.userError "Promoted or omitted non-syscall or ungranted import")
    checks := checks + 3
  for (id,_,k) in CliProduct.mapped do
    let n := k.native
    let run := fun rs qs => CliProduct.bindsMapped rs qs id k
    let replace := fun r => rows.map fun old => if old == n then r else old
    let .elf object symbol version := n.locator | throw (IO.userError "Expected ELF import")
    let changed := [
      run (rows.erase n) reqs, run (n::rows) reqs,
      run (replace {n with supplier := CliWire.systemKey}) reqs,
      run (replace {n with locator := .elf "wrong" symbol version}) reqs,
      run (replace {n with locator := .elf object "wrong" version}) reqs,
      run (replace {n with locator := .elf object symbol "wrong"}) reqs,
      run (replace {n with locator := .syscall 0}) reqs,
      run (replace {n with schema := "wrong"}) (reqs.set (id-1) (n.requirement,"wrong")),
      run (replace {n with requirement := n.requirement ++ "x"})
        (reqs.set (id-1) (n.requirement ++ "x",n.schema)),
      CliProduct.bindsMapped rows reqs id (if k == .errno then .realpath else .errno)]
    if changed.any (· == true) then throw (IO.userError "Accepted forged mapped libc binding")
    checks := checks + changed.length
  if CliProduct.classify rows reqs (rows.map CliLock.Native.requirement).toArray then
    throw (IO.userError "Unclassified provider")
  IO.println s!"cli-publication bytes={pub.size} syscall-adapters={CliProduct.slots.length} native-names={shared.length} ungranted={CliProduct.ungranted.length} mapped-elf={CliProduct.mapped.length} rejected={checks+1} installation=unverified"
