import PsiCliBuild

open Omega.Synchronization.Compiler.CliBuild

private def controls : IO Unit := do
  unless check expected do throw (IO.userError "Lost the reviewed hosted CLI")
  let product := fun ds rs ps ts => ({ expected with
    product := (renderProduct ds rs ps ts).toUTF8 } : Inputs)
  -- Reverting either move or the whole previous product must fail,
  -- even though service declarations and the entry are identical.
  let oldPath := fun (store capture : Bool) => dependencies.map fun d =>
    if store && d.path == "../subsystems/package-manager/project/bundled-build-store" then
      { d with path := "../subsystems/package-manager/bundled-build-store" }
    else if capture &&
        d.path == "../subsystems/package-manager/source-acquisition/local-capture-policy-and-identity" then
      { d with path := "../subsystems/package-manager/local-capture-policy-and-identity", layout := .one }
    else d
  let edits : List Inputs := [
    product (oldPath true false) requests providers targets,
    product (oldPath false true) requests providers targets,
    product (oldPath true true) requests providers targets,
    { expected with root := (renderRoot "otherx.omg").toUTF8 },
    product dependencies.tail requests providers targets,
    product dependencies.reverse requests providers targets,
    product dependencies requests.tail providers targets,
    product dependencies requests.reverse providers targets,
    product dependencies requests (("linux_x86_64","LinuxArm64") :: providers.tail) targets,
    product dependencies requests providers targets.tail,
    { expected with host := (renderHost hostBodies.tail).toUTF8 },
    { expected with host := (renderHost (("LinuxX64","PROFILE_LINUX_ARM64") :: hostBodies.tail)).toUTF8 },
    { expected with entry := (renderEntry reaches.tail).toUTF8 },
    { expected with entry := ((renderEntry reaches).replace "blocks? |app|" "|app|").toUTF8 },
    { expected with entry := ((renderEntry reaches).replace "entry_start" "other_entry").toUTF8 }]
  for e in edits do
    if check e then throw (IO.userError "Accepted a changed hosted CLI contract")
  IO.println s!"Hosted CLI source controls refused {edits.length} changes."

def main (args : List String) : IO Unit := do
  if args == ["--controls"] then return ← controls
  let (survey, dir) ← match args with
    | [dir] => pure (false, dir)
    | ["--survey", dir] => pure (true, dir)
    | _ => throw (IO.userError "Expected the hosted application directory")
  let path := System.FilePath.mk dir
  if survey then
    for file in ["build.omg", "product.omg", "main.omg", "host_target.omg"] do
      unless ← (path / file).pathExists do
        return ← IO.println "hosted-cli declarations=outside-profile execution=unverified"
  let src ← readProject path
  if survey && !check src then
    return ← IO.println "hosted-cli declarations=outside-profile execution=unverified"
  report src
