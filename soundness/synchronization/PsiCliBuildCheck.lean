import PsiCliBuild

open Omega.Synchronization.Compiler.CliBuild

private def controls : IO Unit := do
  unless check expected do throw (IO.userError "Lost the reviewed hosted CLI")
  let product := fun ds rs ps ts => ({ expected with
    product := (renderProduct ds rs ps ts).toUTF8 } : Inputs)
  -- Reverting a single move or the entire old layout must fail, even
  -- when the service requests and the entry remain identical.
  let inputs : List (String × String) := [
    ("../subsystems/compiler/build/inputs/declarations/build-declarations-and-library",
     "../subsystems/compiler/build/inputs/build-declarations-and-library"),
    ("../subsystems/compiler/build/inputs/build_execution/build-execution-inputs",
     "../subsystems/compiler/build/inputs/build-execution-inputs"),
    ("../subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations/data_and_domain_declarations",
     "../subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/data_and_domain_declarations"),
    ("../subsystems/compiler/build/inputs/source/anonymous-owner",
     "../subsystems/compiler/build/inputs/anonymous-owner"),
    ("../subsystems/compiler/psi/artifact/wire/codecs/structural/field_wire",
     "../subsystems/compiler/psi/artifact/wire/structural_field_wire"),
    ("../subsystems/compiler/psi/artifact/wire/codecs/structural/type_wire",
     "../subsystems/compiler/psi/artifact/wire/structural_type_wire")]
  let application : List (String × String) := [
    ("commands/policy", "commands/cli_command_policies"),
    ("inspection", "inspection/inspection_and_diagnostics"),
    ("arguments/options", "arguments/cli_argument_policies"),
    ("execution", "execution/execution_policy"),
    ("project_build/source_to_native", "build/source_to_native"),
    ("project_build/entry", "build/build_entry"),
    ("../subsystems/compiler/source-to-psi/representations/typed-trees/type_records/type_system_indices",
     "../subsystems/compiler/source-to-psi/representations/typed-trees/type_system_indices"),
    ("../subsystems/compiler/psi-to-code", "../subsystems/compiler/psi-to-native"),
    ("../subsystems/compiler/psi-to-code/targets/target", "../subsystems/compiler/psi-to-native/targets/target")]
  let packages : List (String × String) := [
    ("../subsystems/package-manager/project/bundled-build-store", "../subsystems/package-manager/bundled-build-store"),
    ("../subsystems/package-manager/source-acquisition/local/capture-policy-and-identity", "../subsystems/package-manager/local-capture-policy-and-identity")]
  let moved := inputs ++ application ++ packages
  let revert := fun (ds : List Dependency) (paths : String × String) =>
    ds.map fun d =>
      if d.path != paths.1 then d
      else
        let layout := match d.layout with
          | .nested => Layout.nested
          | _ => Layout.one
        { d with path := paths.2, layout }
  let old := fun ds => product ds requests providers targets
  let edits : List Inputs := (moved.map fun pair => old (revert dependencies pair)) ++ [
    { expected with product := ((renderProduct dependencies requests providers targets).replace
        "project_build/host_target.omg" "host_target.omg").toUTF8 },
    old (dependencies.map fun d =>
      if d.path == "../foundation/filesystem" then { d with layout := .one } else d),
    { expected with product := ((renderProduct dependencies requests providers targets).replace
        "@custody_reach[..]" "@system_reach[..]").toUTF8 },
    old (moved.foldl revert dependencies),
    old ((inputs ++ application).foldl revert dependencies),
    old (inputs.foldl revert dependencies),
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
    for file in ["build.omg", "product.omg", "main.omg", "project_build/host_target.omg"] do
      unless ← (path / file).pathExists do
        return ← IO.println "hosted-cli declarations=outside-profile execution=unverified"
  let src ← readProject path
  if survey && !check src then
    return ← IO.println "hosted-cli declarations=outside-profile execution=unverified"
  report src
