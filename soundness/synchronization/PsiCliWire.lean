import PsiSiteWire
import PsiServiceBuild

namespace Omega.Synchronization.Compiler.CliWire
open ExitWire
open ServiceWire (keyHex nameAt traitName callName)

-- These are two literal, single-service Build shapes. No general CLI
-- product, arbitrary Build evaluation or installation is authorized here.
inductive Kind where
  | arguments | stderr
  deriving DecidableEq, Repr

def Kind.service : Kind → String
  | .arguments => "ProcessArguments"
  | .stderr => "StandardError"

def Kind.product : Kind → String
  | .arguments => "indexed_arguments"
  | .stderr => "errors"

def Kind.targets : Kind → List String
  | .arguments => ["linux_x86_64","linux_arm64","macos_arm64","macos_x86_64"]
  | .stderr => ["linux_x86_64"]

def Kind.build (k : Kind) : ByteArray :=
  let bind := fun t => "    Build::bind(plan, " ++ t ++ "::ProgramEntry, |app|::main);\n"
  ("use main.omg as app;\nuse {omega}/build/dependency.omg;\n" ++
    "use {omega}/language/core/authority/process_authority.omg as process;\n\n" ++
    "machine build(plan: @mutable BuildPlan) {\n" ++
    "    plan.product = BuildProduct::Application { name: \"" ++ k.product ++ "\" };\n" ++
    "    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: \"system\" });\n" ++
    "    let reach: [BoundaryServiceReference; 1] = [Build::service::<|process|::" ++ k.service ++ ">(plan)];\n" ++
    "    _ = |dependency|::add(plan, system, @reach[..]);\n" ++ String.join (k.targets.map bind) ++ "}\n").toUTF8

def systemKey := "5dba87cf20c3de1212d275c4297d7a9b052ef7829ce117c5ca33b0948cc93587"

def nominal (owner path : String) :=
  "nominal(package-owner(32:" ++ owner ++ "),path(" ++ path ++ "))"

def owned := nominal systemKey

private def argument := "arguments.omg::ProcessArgumentReader"
private def console := "stderr.omg::ErrorConsole"
private def errorIo := "stderr.omg::LinuxX86ErrorIo"
private def linux := "targets/linux_x86_64/arguments.omg::LinuxX64"
private def arm := "targets/linux_arm64/arguments.omg::LinuxArm64"
private def mac := "targets/macos_arm64/arguments.omg::MacosArm64"

def Kind.owners : Kind → List String
  | .arguments => [argument, mac ++ "CommandLineIo", arm ++ "CommandLineIo", linux ++ "CommandLineIo"]
  | .stderr => [console,errorIo]

def Kind.hierarchy (k : Kind) :=
  let marker := fun s => "nominal(toolchain-owner,path(" ++ s ++ "))"
  let platform := fun s => owned ("targets/linux_x86_64/entry.omg::LinuxX86_64" ++ s)
  ([marker k.service, marker "ProgramStorageEntry",platform "PhysicalEntry",platform "Application"] ++
    k.owners.map owned).zipIdx.map fun (name,i) => (i+1,traitName name,if i == 3 then [2,3] else [])

inductive Arg where
  | i32 | u32 | u64 | cell | view | dest | path | mib | data | length
  deriving DecidableEq

def Arg.encode (a : Arg) :=
  let shape := match a with
    | .i32 => "named(name(i32))"
    | .u32 => "named(name(u32))"
    | .u64 => "named(name(u64))"
    | .cell => "ref-mut(named(name(i32)))"
    | .view => "ref(slice(named(name(u8))))"
    | .dest => "ref-mut(slice(named(name(u8))))"
    | .path => "ref(array(named(name(u8)),literal(20)))"
    | .mib => "ref(array(named(name(i32)),literal(3)))"
    | .data => "ref-mut(array(named(name(u8)),literal(65536)))"
    | .length => "ref-mut(named(name(u64)))"
  "parameter(mutable(" ++ (if shape.startsWith "ref-mut" then "yes" else "no") ++ "),const(no)," ++ shape ++ ")"

inductive Result where
  | unit | i32 | i64 | value
  deriving DecidableEq

structure Method where
  owner : Nat
  name : String
  parameters : List Arg
  result : Result
  contract : String

-- Include every method, even for other targets. A close or getpid
-- declaration has no process-authority reach. Neither creates a grant.
def Kind.methods : Kind → List Method
  | .stderr => [
    ⟨5,"write_line",[.view],.unit,
      "773fc37e65a6383a64f33a2356300232ca43b5eb6c6dc4101ee8c4c357a8109f"⟩,
    ⟨5,"write",[.view],.unit,
      "f1fa7b28aab20878e97a2415f6289c9d5dd29215f7322c9fd499344629e0ecbc"⟩,
    ⟨5,"write_byte",[.i32],.unit,
      "39c67c3fa15ae160573a48e67cde75a731b2959b331c328a728bad08260ccc43"⟩,
    ⟨5,"write_stderr_bytes",[.view],.value,
      "4a7ea2b90d5fefe91eb98f5f7912f4046607687ae738bda0b855910ea08421a3"⟩,
    ⟨6,"write",[.i32,.cell,.u64],.i64,
      "ade358a84fc46f3db29a046471b169d0b6738ea20a93b98a852e378306fdc927"⟩,
    ⟨6,"write_slice",[.i32,.view],.i64,
      "2e0c62dd84959c7b2dde7d7f22ebbc82d5645c851ae821f8bdcee6a033901a2d"⟩]
  | .arguments => [
    ⟨5,"read_argument",[.u64,.dest],.value,
      "446df9f4f1d523cf03525fdbb762de01c4a21a77847af6518a514c1f92913ab0"⟩,
    ⟨6,"getpid",[],.i32,
      "3a1a30e98a8c03cba7d215dee7a2e24d1f82b4f4fcbeeb5627f038f9d5624412"⟩,
    ⟨6,"sysctl",[.mib,.u32,.data,.length,.u64,.u64],.i32,
      "a7595a667ddb6ee9d2354c1d89d8dc90336a0957f82a7e0f42245c99b913303a"⟩,
    ⟨7,"openat",[.i32,.path,.i32,.i32],.i32,
      "431555ac56343ad9e0e31a8e93667b4a3146f7ff8c4074113c4b1663496f4ca8"⟩,
    ⟨7,"close",[.i32],.i32,
      "e631bc15c500285b5151acd656f77137bc3c2af9a7af129bbba935875e6a71cd"⟩,
    ⟨8,"openat",[.i32,.path,.i32,.i32],.i32,
      "91a382f18142eaf68422c9d90107bd9de8a5216cbbb1aa4ffab017ad2be29498"⟩,
    ⟨8,"close",[.i32],.i32,
      "234570d7d4b6b59cc28688b7be04a07a11c1d36350346728c910be30f5c1b776"⟩,
    ⟨7,"read",[.i32,.dest],.i64,
      "b896e700751e83728774ef36eb06f27f4f46ca41badddc77762fe4199388cf12"⟩,
    ⟨8,"read",[.i32,.dest],.i64,
      "f51462e25c0bfe2e923a05d778b4d296ba8316f3b564b6c5c638dace5e0d3cac"⟩]

private def services : Kind → List String
  | .stderr => [
    "5ad1dfcffe3f42ec36e0f6181439db3101f9d923d996551972a71589382eb7e7",
    "e033b47a535b024be43d49ecedc7d75366da4dd2b8dbc8855c4276e4eff15101"]
  | .arguments => [
    "b865546f67d3ca0a6dec64ab9e5a54790bd0e79d2362c126bfed4ba168623b66",
    "297de632e70d48a60cad1cb7761ec9d23f457fef2718e2fb6a9b80537f7b9008",
    "4aaa106438e99ec0d7f3110f74a5858cd3d242f40c48736328ec47c0d268aeb1",
    "d8c519a0d4af4d960ddc743efc6e0b510ccdeb5ef6faa77b95c8446880565e4a"]

-- Each candidate has a separate machine contract, including same-named
-- implementations for inactive target architectures.
structure Offered where
  boundary : Nat
  provider : String
  contract : String

def Kind.candidates : Kind → List Offered
  | .stderr => [
    ⟨1,"stderr.omg::LinuxX86ErrorConsole",
      "ea584324108355cf42fbaddd0873e172819db87c6ea0e0f92f4272f1eec56dc3"⟩,
    ⟨2,"stderr.omg::LinuxX86ErrorConsole",
      "577b1a49dcc19dbcb2dc361ceb27a962b856336153db373fd5f601fbb4fc0210"⟩,
    ⟨3,"stderr.omg::LinuxX86ErrorConsole",
      "8b308c28e4297f73d233cb26bb7f99803e0f76605dbc4bc6348e1a5752df3fb5"⟩,
    ⟨4,"stderr.omg::LinuxX86ErrorConsole",
      "373f7761b7a7340e5bb7b0c0dce66585b2dffcbe9258d77e9592d41ceac70411"⟩]
  | .arguments => [
    ⟨1,arm ++ "ArgumentReader",
      "18a2438cbfc97e4f0aea1b146748317b6f0850d0685cc7240f288509048c94ec"⟩,
    ⟨1,linux ++ "ArgumentReader",
      "cccd211a6738a1c5abddd0ef6b7d89fbea3aee98f148f8637e2ec7d7f6148c3c"⟩,
    ⟨1,mac ++ "ArgumentReader",
      "4293ecd8f98cb46468c52f1cfb2a76b2190f484b5161f493d0837a59fa7ddc50"⟩]

def Kind.offers (k : Kind) : Hosted.Link.Offers :=
  k.candidates.zipIdx.map fun (o,i) => (o.boundary,i+2)

private def checkDecl (spans : Identities) (pair : ScopeDecl × ScopeHeader)
    (pkg owner method : String) (args : List Arg) (contract : Option String)
    (machine : Bool) : Read Unit := do
  let (d,h) := pair
  let path := if machine then owner else owner ++ "::" ++ method
  let state := owner ++ "::" ++ method
  let fn := callName (nominal pkg path) (args.map Arg.encode)
  let semantic := "package:" ++ pkg ++ "::declaration(path(" ++ path ++ ")," ++ fn ++ ")"
  let label := if machine then fn else method
  need (!d.specialized && !d.mayBlock && h.eligible == machine && h.supplied == machine &&
    h.package.map keyHex == some pkg && h.evaluation == label) s!"unexpected header for {path}"
  need ((← nameAt spans d.fields.machine) == nominal pkg owner &&
    (← nameAt spans d.fields.state) == nominal pkg state &&
    (← nameAt spans d.fields.semantic) == semantic &&
    (← nameAt spans d.fields.callable) == fn) s!"unexpected declaration for {path}"
  if let some expected := contract then
    need (keyHex d.fields.contract == expected) s!"wrong contract for {path}"
private def scalar (signed : Bool) (width : Nat) : Read Unit := do
  tag 2; tag (if signed then 1 else 2)
  need ((← word16) == width) "wrong integer width"

private def scalarArg : Arg → Bool
  | .i32 | .u32 | .u64 => true
  | _ => false

private def signature (m : Method) : Read Unit := do
  let index := fun n => do need ((← word32) == n) "wrong signature index"
  index m.parameters.length
  for a in m.parameters do tag (if scalarArg a then 0 else 1)
  let nums := m.parameters.filter scalarArg
  index nums.length
  for a in nums do scalar (a == .i32) (if a == .u64 then 64 else 32)
  index 0 -- no crash routes
  let refs := m.parameters.filter (fun a => !scalarArg a)
  index refs.length
  for (a,i) in refs.zipIdx do
    need ((← word64) == i+1) "wrong argument ID"
    index i; nonzero
    tag 1; tag (if [.view,.path,.mib].contains a then 2 else 3)
    emptyLists 3
  match m.result with
  | .unit => tag 0
  | .i32 | .i64 =>
    tag 1; scalar true (if m.result == .i32 then 32 else 64)
    need ((← word64) == 0) "unexpected result domain"
  | .value => tag 2; nonzero; tag 2; emptyLists 2
  index 0; tag 1; index 0; emptyLists 5
  if m.name == "write_slice" || m.parameters == [.i32,.cell,.u64] then
    ServiceWire.errorPredicates (m.name == "write_slice")
  else emptyLists 2
  emptyLists 3

private def boundary (k : Kind) (id : Nat) (d : ScopeDecl) (m : Method) : Read Unit := do
  need ((← word64) == id) "wrong boundary ID"
  tag 1
  let start ← get
  digest
  need ((services k)[m.owner-5]? == some (keyHex (start.bytes.extract start.pos (start.pos+32))))
    "wrong boundary schema"
  let decl ← get
  skip d.encoded.size
  need (decl.bytes.extract decl.pos (← get).pos == d.encoded) "boundary differs from proof scope"
  emptyLists 1; tag 0; tag 0 -- provider execution, no numeric intrinsic
  need ((← word32) == d.fields.callable && (← word32) == d.fields.machine) "wrong repeated signature"
  tag 0; tag 1; tag 0; tag 1; tag 0
  signature m
  let ceiling : Read Unit := do
    if m.name == "close" || m.name == "getpid" then emptyLists 1
    else need ((← word32) == 1 && (← word64) == 1) "wrong root service"
  ceiling
  tag 0; tag 1
  need ((← word64) == m.owner) "wrong owning service"
  ceiling
  emptyLists 1 -- no synchronous entries

-- Full canonical callable and service schema as framed in the image.
-- The declaration's call contract is a separate commitment.
abbrev Requirement := String × String

structure Reading where
  owner : ByteArray
  graph : CallGraph.Graph
  flags : List Bool
  providers : ServiceWire.Providers
  calls : Array (List SiteWire.Invocation)
  requirements : List Requirement

def read (k : Kind) : Read Reading := do
  let (entry,scope,spans) ← serviceEnvelope
  let n := scope.plan.calls.length
  need (entry == 1 && n > k.candidates.length && scope.rows.size == n+k.methods.length &&
    decide (CallGraph.WellFormed scope.plan) &&
    scope.plan.boundaries == List.range' 1 k.methods.length) "wrong declaration roster"
  need (scope.plan.candidates == k.offers.map (fun (i,t) => (n+i,t))) "unexpected candidate machine"
  let some first := scope.rows[0]? | throw "missing entry"
  let some pkg := first.2.package | throw "missing package"
  checkDecl spans first (keyHex pkg) "main.omg::main" "entry" [] none true
  for (o,i) in k.candidates.zipIdx do
    let some m := k.methods[o.boundary-1]? | throw "missing requirement"
    let some row := scope.rows[i+1]? | throw "missing candidate"
    checkDecl spans row systemKey (o.provider ++ "::" ++ m.name) m.name m.parameters (some o.contract) true
  let (raw,roots) ← match k with
    | .arguments => argumentServices spans
    | .stderr => structuralWithServices true spans
  let services ← raw.mapM fun (id,name,parents) => do pure (id, ← nameAt spans name, parents)
  need (roots == [1] && services == k.hierarchy) "wrong service graph"
  need ((← count) == k.methods.length) "missing or extra boundaries"
  let mut requirements := #[]
  for (m,i) in k.methods.zipIdx do
    let some owner := k.owners[m.owner-5]? | throw "missing service"
    let some pair := scope.rows[n+i]? | throw "missing boundary declaration"
    checkDecl spans pair systemKey owner m.name m.parameters (some m.contract) false
    boundary k (i+1) pair.1 m
    let name ← nameAt spans pair.1.fields.callable
    let some schema := (CliWire.services k)[m.owner-5]? | throw "missing service schema"
    requirements := requirements.push (name,schema)
  SiteWire.callingSignatures
  let selections ← SiteWire.selections spans
  let calls ← SiteWire.behaviors
  let candidates ← SiteWire.candidates spans
  let flags := (scope.rows.toList.take n).map fun (d,_) => d.mayBlock
  return ⟨pkg,CallGraph.project scope.plan,flags,⟨selections,candidates⟩,calls,requirements.toList⟩

private def selection (k : Kind) (target provider : String) : ServiceWire.Selection :=
  let pkg := "package:" ++ systemKey ++ "::"
  let path := if k == .stderr then console else argument
  ⟨target,pkg ++ path,traitName (owned path),owned provider,pkg ++ "conformance(" ++ provider ++ ")",
    none,systemKey,systemKey⟩

private def selected : Kind → List String
  | .arguments => [linux ++ "ArgumentReader",arm ++ "ArgumentReader",
    mac ++ "ArgumentReader",mac ++ "ArgumentReader"]
  | .stderr => ["stderr.omg::LinuxX86ErrorConsole"]

private def candidate (k : Kind) (o : Offered) (machine : Nat) : Option ServiceWire.Candidate := do
  let m ← k.methods[o.boundary-1]?
  let path ← k.owners.head?
  let fn := fun base => callName (owned (base ++ "::" ++ m.name)) (m.parameters.map Arg.encode)
  let row := selection k "linux_x86_64" o.provider
  let slice := m.parameters.contains .view || m.parameters.contains .dest
  let access := if k == .arguments then 3 else 2
  return ⟨o.boundary,fn path,fn path,row.application,row.application,row.provider,row.declaration,
    fn o.provider,fn o.provider,some systemKey,machine,
    if slice then [(0,2,1,access)] else [],if slice then [(0,0)] else [],[1]⟩

def Kind.expected (k : Kind) : ServiceWire.Providers :=
  ⟨k.targets.zipWith (selection k) (selected k),
    k.candidates.zipIdx.filterMap fun (o,i) => candidate k o (i+2)⟩

-- Decode all bodies, including the ones absent from the live closure.
-- The control and provider reports cannot supply any position or count.
structure Image where
  owner : ByteArray
  graph : CallGraph.Graph
  flags : List Bool
  providers : ServiceWire.Providers
  code : List Control.Description
  requirements : List Requirement

def image (k : Kind) : Read Image := do
  let r ← read k
  SiteWire.machineTables
  need ((← count) == r.calls.size) "different number of executable machines"
  return ⟨r.owner,r.graph,r.flags,r.providers,← SiteWire.descriptions r.calls,r.requirements⟩

def decode? (k : Kind) (pub : ByteArray) : Option Image :=
  match (image k).run ⟨pub,0,pub.size,0⟩ with
  | .error _ => none
  | .ok (r,_) => some r

def Fits (k : Kind) (b : ServiceBuild.Project) (ms : List Control.Description) (r : Image) : Prop :=
  b.source = k.build ∧ b.local = true ∧ b.directory.toUTF8.size < 2^64 ∧
  r.owner = b.productKey k.product ∧ r.providers = k.expected ∧ r.providers.offers = k.offers ∧
  r.graph = CallGraph.targets ms ∧ r.flags = ms.map Control.Description.declaration ∧
  r.code = ms

instance (k b ms r) : Decidable (Fits k b ms r) := by unfold Fits; infer_instance

def check (k : Kind) (b : ServiceBuild.Project) (pub : ByteArray) (ms : List Control.Description) : Bool :=
  match decode? k pub with
  | some r => decide (Fits k b ms r)
  | none => false

theorem exact {k b pub ms} (ok : check k b pub ms = true) :
    ∃ r stop, (image k).run ⟨pub,0,pub.size,0⟩ = .ok (r,stop) ∧
      decode? k pub = some r ∧ Fits k b ms r := by
  unfold check decode? at ok
  cases readImage : (image k).run ⟨pub,0,pub.size,0⟩ with
  | error e => simp [readImage] at ok
  | ok pair =>
    obtain ⟨r,stop⟩ := pair
    exact ⟨r,stop,rfl,by simp [decode?,readImage],by simpa [readImage] using ok⟩

theorem unique {k b pub ms alt other} (ok : check k b pub ms = true)
    (again : check k alt pub other = true) :
    b.productKey k.product = alt.productKey k.product ∧ ms = other := by
  obtain ⟨r,_,_,h,_,_,_,owner,_,_,_,_,code⟩ := exact ok
  obtain ⟨t,_,_,j,_,_,_,owner',_,_,_,_,code'⟩ := exact again
  cases Option.some.inj (h.symm.trans j)
  exact ⟨owner.symm.trans owner',code.symm.trans code'⟩

#print axioms exact
#print axioms unique

end Omega.Synchronization.Compiler.CliWire
