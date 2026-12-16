import Init

namespace Omega.Synchronization.Compiler.CliBuild

-- The four checked source files describe the requested installation.
-- No producer-supplied provider, offset or computed effect summary is an
-- input to this comparison. This does not grant any requested service.
structure Inputs where
  root : ByteArray
  product : ByteArray
  entry : ByteArray
  host : ByteArray
  deriving DecidableEq

inductive Layout where | one | lines | nested | custody

structure Dependency where
  aliasName : String
  path : String
  layout : Layout

def dependencies : List Dependency := [
  ⟨"", "../subsystems/compiler/build/inputs/declarations/build-declarations-and-library", .lines⟩,
  ⟨"", "../subsystems/compiler/build/inputs/build_execution/build-execution-inputs", .lines⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table", .lines⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/representations/typed-trees/type_records/type_system_indices", .nested⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/representations/lowered-program", .one⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/representations/checked-program", .one⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/representations/prepared-source", .one⟩,
  ⟨"source_pkg", "../subsystems/source", .one⟩,
  ⟨"foundation", "../subsystems/compiler/foundation", .lines⟩,
  ⟨"psi", "../subsystems/compiler/psi", .one⟩,
  ⟨"", "../subsystems/compiler/build", .one⟩,
  ⟨"", "../subsystems/compiler/build/manifest-planner", .one⟩,
  ⟨"", "../subsystems/compiler/build/publication", .one⟩,
  ⟨"", "../subsystems/compiler/facade", .one⟩,
  ⟨"", "../foundation/arena", .one⟩,
  ⟨"", "../foundation/bounded-process", .one⟩,
  ⟨"", "../foundation/bounded-process/capture_and_syscalls", .one⟩,
  ⟨"", "../foundation/filesystem", .custody⟩,
  ⟨"", "../foundation/worker-host", .one⟩,
  ⟨"", "commands/policy", .one⟩,
  ⟨"", "inspection", .one⟩,
  ⟨"", "arguments/options", .one⟩,
  ⟨"", "execution", .one⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/representations/tokens", .one⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/representations/syntax-trees", .one⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations/data_and_domain_declarations", .nested⟩,
  ⟨"source_to_psi", "../subsystems/compiler/source-to-psi", .lines⟩,
  ⟨"psi_to_native", "../subsystems/compiler/psi-to-code", .lines⟩,
  ⟨"", "project_build/source_to_native", .one⟩,
  ⟨"interpreter", "../subsystems/interpreter", .one⟩,
  ⟨"pkg_mgr", "../subsystems/package-manager", .one⟩,
  ⟨"", "../subsystems/package-manager/project/bundled-build-store", .one⟩,
  ⟨"bignum", "../foundation/bignum", .one⟩,
  ⟨"", "../foundation/wire", .one⟩,
  ⟨"", "../subsystems/compiler/build/inputs/trees", .one⟩,
  ⟨"", "../subsystems/compiler/build/inputs/source/anonymous-owner", .one⟩,
  ⟨"", "../subsystems/package-manager/source-acquisition/local/capture-policy-and-identity", .lines⟩,
  ⟨"", "../subsystems/package-manager/source-acquisition", .one⟩,
  ⟨"", "../subsystems/compiler/build/planning", .one⟩,
  ⟨"", "../subsystems/compiler/psi-to-code/targets/target", .one⟩,
  ⟨"", "../subsystems/compiler/source-to-psi/representations/source-files/custody", .lines⟩,
  ⟨"", "../subsystems/compiler/psi/artifact/codec", .one⟩,
  ⟨"", "../subsystems/compiler/psi/artifact/declaration-encoding", .one⟩,
  ⟨"", "../subsystems/compiler/psi/artifact/publication", .one⟩,
  ⟨"", "../subsystems/compiler/psi/artifact/wire", .one⟩,
  ⟨"", "../subsystems/compiler/psi/artifact/wire/codecs/structural/field_wire", .lines⟩,
  ⟨"", "../subsystems/compiler/psi/artifact/wire/codecs/structural/type_wire", .one⟩,
  ⟨"", "../subsystems/source/analysis", .one⟩,
  ⟨"", "project_build/entry", .one⟩]

-- Use the same service identities for the Build and entry. The entry
-- imports filesystem_authority under a shorter local alias.
abbrev Service := String × String

def requests : List Service := [
  ("process_authority","StandardInput"), ("process_authority","StandardOutput"),
  ("process_authority","StandardError"), ("process_authority","ProcessArguments"),
  ("process_exit","ProcessExit"), ("fsauth","FilesystemContentRead"),
  ("fsauth","FilesystemContentWrite"), ("fsauth","FilesystemMetadataQuery"),
  ("fsauth","FilesystemMetadataMutation"), ("fsauth","FilesystemNamespaceMutation"),
  ("fsauth","DirectoryEnumeration"), ("time_host","TimeHost"), ("vm","OsPageMemory")]

def reaches : List Service := [
  ("process_authority","ProcessArguments"), ("process_authority","StandardOutput"),
  ("process_authority","StandardError"), ("process_exit","ProcessExit"),
  ("fsauth","FilesystemContentRead"), ("fsauth","FilesystemContentWrite"),
  ("fsauth","FilesystemMetadataQuery"), ("fsauth","FilesystemMetadataMutation"),
  ("fsauth","FilesystemNamespaceMutation"), ("fsauth","DirectoryEnumeration"),
  ("vm","OsPageMemory")]

def providers := [("linux_x86_64","LinuxX64"), ("linux_arm64","LinuxArm64"),
  ("windows_x86_64","WindowsX64"), ("windows_arm64","WindowsArm64"),
  ("macos_x86_64","MacosX64"), ("macos_arm64","MacosArm64")]

def hostBodies := [("LinuxX64","PROFILE_LINUX_X64"), ("LinuxArm64","PROFILE_LINUX_ARM64"),
  ("WindowsX64","PROFILE_WINDOWS_X64"), ("WindowsArm64","PROFILE_WINDOWS_ARM64"),
  ("MacosX64","PROFILE_MACOS_X64"), ("MacosArm64","PROFILE_MACOS_ARM64")]

def targets := ["windows_x86_64","windows_arm64","linux_x86_64",
  "linux_arm64","macos_arm64","macos_x86_64"]

private def imports (fs : String) :=
  "use {omega}/language/core/authority/filesystem_authority.omg as " ++ fs ++ ";\n" ++
  "use {omega}/language/core/authority/process_authority.omg;\n" ++
  "use {omega}/language/core/process/process_exit.omg;\n"

private def system := "let system: DependencyDescription = |dependency|::from_source(Source::Bundled {"

def renderRoot (file : String) : String :=
  "use {omega}/build/dependency.omg;\n\nmachine build(builder: @mutable BuildPlan) {\n    " ++
  system ++ "\n        name: \"system\"\n    });\n" ++
  "    _ = |dependency|::add(builder, system);\n" ++
  "    builder.product = BuildProduct::InterpretedBuild { entry: \"" ++ file ++ "\" };\n}\n"

private def reference (entry : Bool) (s : Service) : String :=
  let qualifier := if entry && s.1 == "fsauth" then "auth" else s.1
  "|" ++ qualifier ++ "|::" ++ s.2

-- The filesystem dependency has its own requested subset. It cannot
-- inherit all services requested from the bundled system package.
def custodyRequests : List Service := [
  ("fsauth","FilesystemContentRead"), ("fsauth","FilesystemContentWrite"),
  ("fsauth","FilesystemMetadataQuery"), ("fsauth","FilesystemMetadataMutation"),
  ("fsauth","FilesystemNamespaceMutation")]

private def serviceLine (s : Service) : String :=
  "        Build::service::<" ++ reference false s ++ ">(builder)"

private def Dependency.render (d : Dependency) : String :=
  let lhs := if d.aliasName.isEmpty then "_" else "let " ++ d.aliasName ++ ": DependencyRegistration"
  let start := "    " ++ lhs ++ " = Build::dependency("
  let location := "location: \"" ++ d.path ++ "\""
  let path := "|dependency|::from_source(Source::Path {"
  match d.layout with
  | .one => start ++ "builder, " ++ path ++ " " ++ location ++ " }));\n"
  | .lines => start ++ "\n        builder,\n        " ++ path ++ " " ++ location ++ " })\n    );\n"
  | .nested => start ++ "\n        builder,\n        " ++ path ++ "\n            " ++ location ++
      "\n        })\n    );\n"
  | .custody =>
    "    let custody: DependencyDescription = " ++ path ++ " " ++ location ++ " });\n" ++
    "    let custody_reach: [BoundaryServiceReference; " ++ toString custodyRequests.length ++ "] = [\n" ++
    String.intercalate ",\n" (custodyRequests.map serviceLine) ++ "\n    ];\n" ++
    "    _ = |dependency|::add(builder, custody, @custody_reach[..]);\n"

def renderProduct (deps : List Dependency) (services : List Service)
    (hosts : List (String × String)) (platforms : List String) : String :=
  let host := fun (p : String × String) =>
    "    Build::select_provider::<|hosted|::HostTarget, |hosted|::" ++ p.2 ++ ">(builder, " ++ p.1 ++ ");\n"
  let bind := fun t => "    Build::bind(builder, " ++ t ++ "::ProgramEntry, |app|::entry_start);\n"
  "use main.omg as app;\nuse project_build/host_target.omg as hosted;\nuse {omega}/build/dependency.omg;\n" ++
  imports "fsauth" ++ "use {system}/time_host.omg;\nuse {system}/virtual_memory.omg as vm;\n\n" ++
  "machine build(\n    builder: @mutable BuildPlan\n) {\n" ++
  "    builder.product = BuildProduct::Application { name: \"omega\" };\n" ++
  String.join (deps.map Dependency.render) ++
  "    " ++ system ++ " name: \"system\" });\n" ++
  "    let system_reach: [BoundaryServiceReference; " ++ toString services.length ++ "] = [\n" ++
  String.intercalate ",\n" (services.map serviceLine) ++ "\n    ];\n" ++
  "    _ = |dependency|::add(builder, system, @system_reach[..]);\n" ++
  String.join (hosts.map host) ++ String.join (platforms.map bind) ++ "}\n"

def renderEntry (services : List Service) : String :=
  "use application.omg as app;\n" ++ imports "auth" ++
  "use {system}/virtual_memory.omg as vm;\n\nmachine entry_start()\n    reaches " ++
  String.intercalate " + " (services.map (reference true)) ++
  "\n    blocks?\n    crashes? Trap\n    crashes? Abort\n    terminates?\n{\n    blocks? |app|::run();\n}\n"

def renderHost (bodies : List (String × String)) : String :=
  let profile := "    machine profile(\n    ) -> u8\n        reaches none"
  let body := fun (b : String × String) =>
    "\npublic " ++ b.1 ++ " satisfies HostTarget {\n" ++ profile ++
      "\n    {\n        |targets|::" ++ b.2 ++ "\n    }\n}\n"
  "// The target of the compiler executable supplies the default for omitted --target.\n" ++
  "use {backend_target}/target_profile.omg as targets;\n\npublic boundary trait HostTarget {\n" ++
  profile ++ ";\n}\n" ++ String.join (bodies.map body)

def expected : Inputs :=
  ⟨(renderRoot "product.omg").toUTF8,
   (renderProduct dependencies requests providers targets).toUTF8,
   (renderEntry reaches).toUTF8, (renderHost hostBodies).toUTF8⟩

def check (src : Inputs) := decide (src = expected)

def Covered : Prop :=
  requests.Nodup ∧ reaches.Nodup ∧ (∀ s ∈ reaches, s ∈ requests) ∧
  ("process_authority","ProcessArguments") ∈ reaches ∧
  custodyRequests.Nodup ∧ (∀ s ∈ custodyRequests, s ∈ reaches) ∧
  targets.Nodup ∧ (providers.map Prod.fst).Perm targets ∧
  providers.map Prod.snd = hostBodies.map Prod.fst ∧ (hostBodies.map Prod.fst).Nodup ∧
  (hostBodies.map Prod.snd).Nodup ∧ (dependencies.map (·.path)).Nodup

private theorem coverage : Covered := by
  unfold Covered
  repeat' first | apply And.intro | decide

theorem exact {src} (ok : check src = true) :
    src.root = (renderRoot "product.omg").toUTF8 ∧
    src.product = (renderProduct dependencies requests providers targets).toUTF8 ∧
    src.entry = (renderEntry reaches).toUTF8 ∧
    src.host = (renderHost hostBodies).toUTF8 ∧ Covered := by
  have equal : src = expected := of_decide_eq_true ok
  subst src
  exact ⟨rfl,rfl,rfl,rfl,coverage⟩

theorem changed {a b} (ok : check a = true) (different : a ≠ b) : check b = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  have left : a = expected := of_decide_eq_true ok
  exact different (left.trans (of_decide_eq_true other : b = expected).symm)

#print axioms exact
#print axioms changed

-- Only the fixed adjacent files can complete this declaration. In
-- particular, do not follow paths proposed by an interpreted Build.
private def readSource (dir : System.FilePath) (file : String) : IO ByteArray := do
  let path := dir / file
  unless (← path.symlinkMetadata).type == .file do
    throw (IO.userError s!"Expected a regular hosted CLI source: {file}")
  IO.FS.readBinFile path

def readAt (path : System.FilePath) (root : ByteArray) : IO Inputs := do
  let product ← readSource path "product.omg"
  let entry ← readSource path "main.omg"
  let host ← readSource path "project_build/host_target.omg"
  return ⟨root,product,entry,host⟩

def readProject (path : System.FilePath) : IO Inputs := do
  readAt path (← readSource path "build.omg")

def report (src : Inputs) : IO Unit := do
  unless check src do
    if src.root != expected.root then throw (IO.userError "Unreviewed hosted CLI build.omg")
    if src.product != expected.product then throw (IO.userError "Unreviewed hosted CLI product.omg")
    if src.entry != expected.entry then throw (IO.userError "Unreviewed hosted CLI main.omg")
    throw (IO.userError "Unreviewed hosted CLI project_build/host_target.omg")
  IO.println (s!"hosted-cli declarations=checked dependencies={dependencies.length} requests={requests.length}" ++
    s!" entry-reaches={reaches.length} targets={targets.length} execution=unverified")

end Omega.Synchronization.Compiler.CliBuild
