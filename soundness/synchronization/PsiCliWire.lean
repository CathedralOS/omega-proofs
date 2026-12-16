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

def systemKey := "ba945c0e3f90a72d174ce0a59b4af2352f60e9573f90c987722b3b90cc14f3d0"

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
      "5dff59b33f43ebc1e2dfaf3695bcf4c2ed3c68917cd8d2e56f9019e1ecc76586"⟩,
    ⟨5,"write",[.view],.unit,
      "6afde6349ae1593c6046e445506e4a67d985f6583fc32eb93833f0f9e4b78269"⟩,
    ⟨5,"write_byte",[.i32],.unit,
      "2753d2041814adec94ac2473d39f2f40acee42e906ad469a6ab478cd6358f67a"⟩,
    ⟨5,"write_stderr_bytes",[.view],.value,
      "45f42b458c7b6d4f302ee3dcb84e397a29075d9b3890c226bb7f3af85ad51052"⟩,
    ⟨6,"write",[.i32,.cell,.u64],.i64,
      "ecd24244029cca4934dc3458a9fd64ef1970573e198d05325dae853c3783194b"⟩,
    ⟨6,"write_slice",[.i32,.view],.i64,
      "8361d47c12f3e6db0e013999cc8019f316c9f948870be6758ae8e706d5bc847b"⟩]
  | .arguments => [
    ⟨5,"read_argument",[.u64,.dest],.value,
      "7090cc377298c55a9aaa3b0328cf4b5904fb5d33734b4da649b4c137720408db"⟩,
    ⟨6,"getpid",[],.i32,
      "2c2e3e2a5ae3c3ec8d1fa6569549f4263b45ccb4fc556d5f2b1a1f7cf26b79f8"⟩,
    ⟨6,"sysctl",[.mib,.u32,.data,.length,.u64,.u64],.i32,
      "bd61709a0df5032c65b7544d29d7359a1a41c60d0dad0b79b6ff44c622e486aa"⟩,
    ⟨7,"openat",[.i32,.path,.i32,.i32],.i32,
      "3dd43829e5392ee0f0dbf66c99e5a0f2b046c426a8b4853d9172a0e575f39269"⟩,
    ⟨7,"close",[.i32],.i32,
      "699f36456e3621a82a2dd6818b3cd2dc73c4ae5ad6a00ec1c1aebd97ba8f62a4"⟩,
    ⟨8,"openat",[.i32,.path,.i32,.i32],.i32,
      "0c745d9fe8df40d113990e2793f1275a0893fabc1803eb4bb15d883c5440e0cc"⟩,
    ⟨8,"close",[.i32],.i32,
      "c812e22ce5eedb959851bc40cf8e8b7b47f3b563478a4cf473738efb1d509099"⟩,
    ⟨7,"read",[.i32,.dest],.i64,
      "191ec8da58a46db5ba6ae0bf16186740ea5dd49d4a4552995bc4eae0dc05b9b0"⟩,
    ⟨8,"read",[.i32,.dest],.i64,
      "6f19ca558cc61e5fdf4f2017cd2e1254335c5f9702119d7ff0a71d0158763c65"⟩]

private def services : Kind → List String
  | .stderr => [
    "6105807f7d2c99e35d8c6ae69895604ec57f5388745f4090774741230fa3f699",
    "269264193a9672c501a54f9d9a59197aa361a660156f00baf09010f351e02a68"]
  | .arguments => [
    "11b9d23cc217db1b84b87e8f988f485497d4675afc7c144fe8b6d29386b2df4f",
    "ae7995c41dd18562ad1b492d4d7e09fc699fc1d068efb791808a03018acb190f",
    "c905e1bcadd7fd87239753c05a7639b17be297c0c55d61c3544728bf016e4f8b",
    "202bed8d87da4014db61e1b09e5c8788e487879043585b3e273d9bc4ca684a5b"]

-- Each candidate has a separate machine contract, including same-named
-- implementations for inactive target architectures.
structure Offered where
  boundary : Nat
  provider : String
  contract : String

def Kind.candidates : Kind → List Offered
  | .stderr => [
    ⟨1,"stderr.omg::LinuxX86ErrorConsole",
      "68bda9a5019a8b71432d51a28f4dd23c35d6cc295247c4677920aa7b3bdd437b"⟩,
    ⟨2,"stderr.omg::LinuxX86ErrorConsole",
      "5566830739ebe7d4d45e06eea61d207ceccd8a04e4fdb00be05dd005d541e65e"⟩,
    ⟨3,"stderr.omg::LinuxX86ErrorConsole",
      "72cce5e6ed984bcb54efd04a77cfb2edda549e7890a21e5fe615017c5eb7cb4f"⟩,
    ⟨4,"stderr.omg::LinuxX86ErrorConsole",
      "a0496f427f8aab284a6f0cdffa45b0e976c01f24ef44607fa46160db058c1f1f"⟩]
  | .arguments => [
    ⟨1,arm ++ "ArgumentReader",
      "3c8e5fa86b3f8a9a5b0a9056edcc336917d2394748c16f4fc9d687bb56bdcd64"⟩,
    ⟨1,linux ++ "ArgumentReader",
      "e2d30a58b39327411662d66f93f53ca7c9b31679d383f832ee6c8370c3c2192e"⟩,
    ⟨1,mac ++ "ArgumentReader",
      "cc2fa7fe2e9f2759610b86db96ab3fa16b82c378376b644a07474528b0da4ada"⟩]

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
