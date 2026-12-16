import PsiCliProduct

open Omega.Synchronization.Compiler

private def storageControls (pub : ByteArray) : IO Unit := do
  let some spans := CliProduct.names? pub | throw (IO.userError "Missing declaration names")
  let table := CliRuns.slots.map fun s => (2*s.id,12,0)
  unless CliRuns.installed table do throw (IO.userError "Invalid local model")
  let mut rejected := 0
  for s in CliRuns.slots do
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

-- Diagnostic only. No provider or execution capability is issued here.
def main (args : List String) : IO Unit := do
  let [image,host,pin] := args |
    throw (IO.userError "Expected publication, receiver lock and independent BLAKE3 pin")
  let pub ← IO.FS.readBinFile image
  let lock ← IO.FS.readBinFile host
  let approved ← IO.FS.readBinFile pin
  unless CliProduct.review pub lock approved do
    throw (IO.userError "Unreviewed publication or installed Linux adapter inventory")
  storageControls pub
  let some (reqs,_) := CliProduct.decode? pub | throw (IO.userError "Unsupported requirements")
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
