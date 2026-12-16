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

def systemKey := "88e67aa54b342488937b2a0919ed812febd3aeba716784e820639bb230da5438"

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
      "c2329c8cf7b5c05bac902be022d9d16c19a845c5aa028264a1f240d144ba4559"⟩,
    ⟨5,"write",[.view],.unit,
      "8de24dadfdc5d93bfb973e2d23aaba298582fdef72b1e75fafd8364a44007217"⟩,
    ⟨5,"write_byte",[.i32],.unit,
      "d0b1595af515b94c068536cb0f8a9f34a9d660a5197b8ccfd570cb11bbbdae27"⟩,
    ⟨5,"write_stderr_bytes",[.view],.value,
      "a06b3b267bb1c9e80228ceffbc65caf17c20751cf63f8f7f66eabb9d54541c0b"⟩,
    ⟨6,"write",[.i32,.cell,.u64],.i64,
      "9c2538b1c977b2a8b091c03dd0bf88567a0c74a453b82a22186fa00cde8fc7d5"⟩,
    ⟨6,"write_slice",[.i32,.view],.i64,
      "b6e0168e8a2c71b772be1f4d1651b2451bea672dbb09038d4d27c28bf15beaa3"⟩]
  | .arguments => [
    ⟨5,"read_argument",[.u64,.dest],.value,
      "23e58c43d05c80ad4fcd3e3e88a371fcba10d6bd1be9b0c2b1d46c2c1ee8dd73"⟩,
    ⟨6,"getpid",[],.i32,
      "270ef7796c80dec5da689a3b3e7376c12736c356bc4fdb91ab3b9dda31208816"⟩,
    ⟨6,"sysctl",[.mib,.u32,.data,.length,.u64,.u64],.i32,
      "50c108e444b5d171fd896a30cde3aa05d5d8c4276f65c19a12d62aab2a20a3d9"⟩,
    ⟨7,"openat",[.i32,.path,.i32,.i32],.i32,
      "2aa2fb914923687ce8e95aebab552735e6d6c6e1a557d05efa42c60391814804"⟩,
    ⟨7,"close",[.i32],.i32,
      "888e42f62c559b8705abac1b1153958da4b0498b8b59ba10e3a5c865f6bb24c5"⟩,
    ⟨8,"openat",[.i32,.path,.i32,.i32],.i32,
      "d157d607030f24b1ba60e147270fb80132dba08c90f2ff96b50e98c0c5096d2a"⟩,
    ⟨8,"close",[.i32],.i32,
      "0e66f456b9638c387e986885c138fae945f110e51899289bf06b8747b2ec9a41"⟩,
    ⟨7,"read",[.i32,.dest],.i64,
      "d88a271494845c10992e7798a1f342aa3729cf3f39ded09b842c0cb5cb3b7fcb"⟩,
    ⟨8,"read",[.i32,.dest],.i64,
      "eb12aa4ef475edf11ef4528fa7f926a6fe178ac54d5d4380fa7171ce9fe03f00"⟩]

private def services : Kind → List String
  | .stderr => [
    "53fdbe30cdf8f6d9b2242465ceb56d5525fc3f63af66e8cacda08e845312f576",
    "1c2a014c37757738f9f8a3edf763dfd1dc0a77920d5b493eb661c51a2afed756"]
  | .arguments => [
    "ab961800a9a394920eb57c630a33e1baeed743f0507b41ccb946cb186644a5b0",
    "4bff309cd07dbb42c6d30737cd91949df26d5989c2f24b9a9b43ab78e90dd87f",
    "1c48162110b9fb9a578806099a270047b23723d2425b2c0c2a743847eb5fe6b6",
    "61356d49078ef4eb2ff01279efb95d7807affa36985168df76b5f4e460d88e13"]

-- Each candidate has a separate machine contract, including same-named
-- implementations for inactive target architectures.
structure Offered where
  boundary : Nat
  provider : String
  contract : String

def Kind.candidates : Kind → List Offered
  | .stderr => [
    ⟨1,"stderr.omg::LinuxX86ErrorConsole",
      "a43d4ffe0ac878425ec9b6f85515fc2d2778ff296c318292abf6737a9bc35127"⟩,
    ⟨2,"stderr.omg::LinuxX86ErrorConsole",
      "a3eb32db676f3ff24a4018b2dbd38a101f646711cd45976fd53486a1bbd446b2"⟩,
    ⟨3,"stderr.omg::LinuxX86ErrorConsole",
      "7da5ed12b3f2fdc9f410733508f7dba06edb2e01740fdb68b60fbb529f9a20fc"⟩,
    ⟨4,"stderr.omg::LinuxX86ErrorConsole",
      "a714cfd2170ae563c74cb1359c5465d52d091ef8e5c1b7e02bd18150bc38dbf4"⟩]
  | .arguments => [
    ⟨1,arm ++ "ArgumentReader",
      "30754c126429f15808402da924f80bb1bf7ebcfe6b7207dd75a76cf26a2588b3"⟩,
    ⟨1,linux ++ "ArgumentReader",
      "ebb74f81601d8f5c9eef646c227294d03f570bdc776a560cd142536e567c8b1c"⟩,
    ⟨1,mac ++ "ArgumentReader",
      "764f0cd1eb9cca04d701606cf4732ebcb19fb6c15e16779a646c33a67bd2d1d2"⟩]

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

structure Reading where
  owner : ByteArray
  graph : CallGraph.Graph
  flags : List Bool
  providers : ServiceWire.Providers
  calls : Array (List SiteWire.Invocation)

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
  for (m,i) in k.methods.zipIdx do
    let some owner := k.owners[m.owner-5]? | throw "missing service"
    let some pair := scope.rows[n+i]? | throw "missing boundary declaration"
    checkDecl spans pair systemKey owner m.name m.parameters (some m.contract) false
    boundary k (i+1) pair.1 m
  SiteWire.callingSignatures
  let selections ← SiteWire.selections spans
  let calls ← SiteWire.behaviors
  let candidates ← SiteWire.candidates spans
  let flags := (scope.rows.toList.take n).map fun (d,_) => d.mayBlock
  return ⟨pkg,CallGraph.project scope.plan,flags,⟨selections,candidates⟩,calls⟩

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

def image (k : Kind) : Read Image := do
  let r ← read k
  SiteWire.machineTables
  need ((← count) == r.calls.size) "different number of executable machines"
  return ⟨r.owner,r.graph,r.flags,r.providers,← SiteWire.descriptions r.calls⟩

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
