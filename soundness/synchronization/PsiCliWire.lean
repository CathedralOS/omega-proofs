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

def systemKey := "61f65409d86ea21105d758c61a5a665e209da532b0a85753950f0de23595cebc"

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
      "b0c0101d8bdf7c7bd734e8249741dba13483387896aedd7640ac8a59f9fe9dab"⟩,
    ⟨5,"write",[.view],.unit,
      "411d0d4309d1ea61c90b789372c5a7d6dcc3b20a5c5f4a6dae392a14a6d40cfd"⟩,
    ⟨5,"write_byte",[.i32],.unit,
      "e68c46a285e5da42e7751f56cdf6a3974b35c7c9576fa3f0f4bb92ee93aed416"⟩,
    ⟨5,"write_stderr_bytes",[.view],.value,
      "374e8e909df7e8597c45a90abec544bd2da24e603da7f8c82f7ec39c06332332"⟩,
    ⟨6,"write",[.i32,.cell,.u64],.i64,
      "16891abd0ab826893e45f61fe635718eac0ced87cdcd0c028cbbcea4038241fe"⟩,
    ⟨6,"write_slice",[.i32,.view],.i64,
      "43309a6f8b50db8909b70ccb84cf9139f5be86ac293e8e80d16dc59cd1e547ae"⟩]
  | .arguments => [
    ⟨5,"read_argument",[.u64,.dest],.value,
      "95b3628924fb665aa38173da056d9655c4959eeff3232d6f401ba49ee87b605b"⟩,
    ⟨6,"getpid",[],.i32,
      "4c45b1c3a9c3f7b308bf31d3cf1efd04d40e2d87f90e711a14ac29ad9c984c0f"⟩,
    ⟨6,"sysctl",[.mib,.u32,.data,.length,.u64,.u64],.i32,
      "19e6c244ac86a520f0633c48fa9a31adff70a280894ec2b5566fdf08ab456770"⟩,
    ⟨7,"openat",[.i32,.path,.i32,.i32],.i32,
      "ff9a6bccd6076d8e9767ebb13e3d7ed3e71c8a241630558122942c2a1ae864e6"⟩,
    ⟨7,"close",[.i32],.i32,
      "28f2acf944d05e556f8fd6c69513f7814aaf140d89bd903e7f9b04171596a87c"⟩,
    ⟨8,"openat",[.i32,.path,.i32,.i32],.i32,
      "1cd4bc4b08318e17fc1396fc208c7b3dd800c5225ff04b137eca541fdaffeac7"⟩,
    ⟨8,"close",[.i32],.i32,
      "7b747a0817a46c3ec6ddd5d93cc89816a2c7799bd9ad4ede973997f06f852c27"⟩,
    ⟨7,"read",[.i32,.dest],.i64,
      "f6e5b8b04e8f89611ffbc4e5a9b83550429ea5e8ffb687f4ac6124106fd8b143"⟩,
    ⟨8,"read",[.i32,.dest],.i64,
      "bfc15880ceb5b19d94d272300487b485d6e32267a26b248e3aa486260c3070eb"⟩]

private def services : Kind → List String
  | .stderr => [
    "2330e277096937bdd6c7eb7057a8d3d7c2b32a398c43e15fb6737fe50ab96323",
    "ea47dc897c3109d5734de96476e1ddb29003dce763af625006fbdfa18fa8c5a1"]
  | .arguments => [
    "d8780d44deb7712bd9ac312a69d154e13b517798d9ae0e285101a4965c225c91",
    "5dddc5657995cf310758f7d03061f0ff13e07ac1dc43034a389ad71de1522f1f",
    "d3a0030826693582f3f289d948ace10686d742d70e18ec759c45191f7ac62ddd",
    "827657e8283b08b062b3179f4c59df29549428af8ce9cc0a859bba4580242c7a"]

-- Each candidate has a separate machine contract, including same-named
-- implementations for inactive target architectures.
structure Offered where
  boundary : Nat
  provider : String
  contract : String

def Kind.candidates : Kind → List Offered
  | .stderr => [
    ⟨1,"stderr.omg::LinuxX86ErrorConsole",
      "10fb7e6516023cbfca3786c5bb0a31f3c50ce5b6723452abcb576344ce2be06e"⟩,
    ⟨2,"stderr.omg::LinuxX86ErrorConsole",
      "fdbfed3b8084b68926141a5539b405be961d131a8fc40b17ec624a4896612f89"⟩,
    ⟨3,"stderr.omg::LinuxX86ErrorConsole",
      "84db13fc1dff128b7511445f0805152e15a3f4952b831d0b9eb838676b106ae6"⟩,
    ⟨4,"stderr.omg::LinuxX86ErrorConsole",
      "748f9569781c276d260d66532f635dda3e9dc264fb21bdf2a6ef34708787846c"⟩]
  | .arguments => [
    ⟨1,arm ++ "ArgumentReader",
      "1e8b0e386afad3a426fa1bdd1b6ef443a62e962e2a2d898f315d72b585fab907"⟩,
    ⟨1,linux ++ "ArgumentReader",
      "3ea2995adc2b4e30988b6f0a4ec9373f66797e7a58d4341863ef6ffd6a68c18b"⟩,
    ⟨1,mac ++ "ArgumentReader",
      "8b2f8df20c80d3b466c914c8c4d59398f27969a1fea2f8a136cdbccb48e56516"⟩]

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
