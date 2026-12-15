import PsiCliBuild

open Omega.Synchronization.Compiler.CliBuild

private def controls : IO Unit := do
  unless check expected do throw (IO.userError "Lost the reviewed hosted CLI")
  let product := fun ds rs ps ts => ({ expected with
    product := (renderProduct ds rs ps ts).toUTF8 } : Inputs)
  -- Reverting a single move or the entire old layout must fail, even
  -- when the service requests and the entry remain identical.
  let moved : List (String × String) := [
    ("commands/cli_command_policies", "cli_command_policies"),
    ("commands/compile_reporting_and_metrics", "compile_reporting_and_metrics"),
    ("inspection/inspection_and_diagnostics", "inspection_and_diagnostics"),
    ("build/project_build_and_compile_flags", "project_build_and_compile_flags"),
    ("saved_program/run_and_saved_program", "run_and_saved_program"),
    ("../subsystems/compiler/psi-to-code", "../subsystems/compiler/psi-to-native"),
    ("build/source_to_native", "source_to_native"),
    ("../subsystems/compiler/psi-to-code/targets/target", "../subsystems/compiler/psi-to-native/targets/target"),
    ("execution/execution_policy", "execution_policy"),
    ("arguments/cli_argument_policies", "cli_argument_policies"),
    ("arguments/cli_subcommand_arguments", "cli_subcommand_arguments"),
    ("build/build_entry", "build_entry"),
    ("../subsystems/package-manager/project/bundled-build-store", "../subsystems/package-manager/bundled-build-store"),
    ("../subsystems/package-manager/source-acquisition/local-capture-policy-and-identity", "../subsystems/package-manager/local-capture-policy-and-identity")]
  let revert := fun (ds : List Dependency) (paths : String × String) =>
    ds.map fun d => if d.path == paths.1 then { d with path := paths.2, layout := .one } else d
  let old := fun ds => product ds requests providers targets
  let edits : List Inputs := (moved.map fun pair => old (revert dependencies pair)) ++ [
    old (moved.foldl revert dependencies),
    old ((moved.take 12).foldl revert dependencies),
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
