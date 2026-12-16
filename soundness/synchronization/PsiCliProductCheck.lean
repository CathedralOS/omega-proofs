import PsiCliProduct

open Omega.Synchronization.Compiler

-- Diagnostic only. No provider or execution capability is issued here.
def main (args : List String) : IO Unit := do
  let [image,host,pin] := args |
    throw (IO.userError "Expected publication, receiver lock and independent BLAKE3 pin")
  let pub ← IO.FS.readBinFile image
  let lock ← IO.FS.readBinFile host
  let approved ← IO.FS.readBinFile pin
  unless CliProduct.review pub lock approved do
    throw (IO.userError "Unreviewed publication or installed Linux adapter inventory")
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
  for (id,_,_,_) in CliProduct.excluded do
    let some req := reqs[id-1]? | throw (IO.userError "Missing exclusion")
    let changed := rows.map fun r => if r.requirement == req.1 then { r with locator := .syscall 257 } else r
    if CliProduct.classify changed reqs shared.toArray ||
        CliProduct.classify rows reqs (shared.erase req.1).toArray ||
        CliProduct.methods.any (fun m => CliLock.bindsFor CliProduct.supplier rows reqs (id,m)) then
      throw (IO.userError "Promoted or omitted excluded import")
    checks := checks + 3
  if CliProduct.classify rows reqs (rows.map CliLock.Native.requirement).toArray then
    throw (IO.userError "Unclassified provider")
  IO.println s!"cli-publication bytes={pub.size} entry-adapters={CliProduct.slots.length} native-names={shared.length} ungranted=2 unsupported-elf=2 rejected={checks+1} installation=unverified"
