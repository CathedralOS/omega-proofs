import PsiCliWire

namespace Omega.Synchronization.Compiler.StorageWire
open ExitWire
open ServiceWire (keyHex)

-- Two reviewed Build inputs. The host supplies the directory, target and
-- independent publication. No new authority flows from a guest.
inductive Kind where
  | metadata | buffer
  deriving BEq, DecidableEq

def Kind.product : Kind → String
  | .metadata => "metadata_query"
  | .buffer => "round_trip"

def Kind.build : Kind → ByteArray
  | .metadata => r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as auth;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "metadata_query" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|auth|::FilesystemMetadataQuery>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
}
"#.toUTF8
  | .buffer => r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/virtual_memory.omg as vm;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "round_trip" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}
"#.toUTF8

def Kind.offers : Kind → Hosted.Link.Offers
  | .metadata => (List.range' 1 98).map fun i => (i,i+1)
  | .buffer => [(1,2),(1,5),(1,8),(1,11),(2,3),(2,6),(2,9),(2,12),(3,4),(3,7),(3,10),(3,13),(4,14)]

-- Exact PSITERM 325 table commitments for these two SDK profiles.
-- The dimensions below are reviewed sizes, never caller-supplied offsets.
private abbrev Stamp := Nat × Nat

private structure Catalog where
  names : Stamp
  types : Stamp
  boundaries : Stamp
  abi : Stamp
  selections : Stamp
  candidates : Stamp
  contracts : Stamp
  -- Bytes after each repeated callable, in declaration order.
  signatures : List Nat

private def catalog : Kind → Catalog
  | .metadata => {
    names := (1209195,0xae359fe88d5a0f9d4cd44164160626ab5e41b90da28bd75c3dd913d2fcb4a8e3)
    types := (25523,0xf46d045bedd381485ae3e9bbdc134c8209897abcb864145818993ffb6f62d63a)
    boundaries := (41028,0xe6847bd47ed589b32708be9457acf9b1272245109cf1ca493ac55398c631a326)
    abi := (228532,0xb46aa7d36f7d97a6814f2f2739259bd67e30ccd69c8fceadf2124ff2d5090268)
    selections := (315,0x4ca083e31649ce8832b5142d17c43c54c6158f82155f10b57ba0adcaacd3b562)
    candidates := (15426,0x7a2689760d57c9657575063b8ff04b2cb014d8a1ed7e264d08932c304e8acce0)
    contracts := (810082,0xad40f3d2be8771f45becf4c15c01e692047373c040e308da6d106de8054b8ba7)
    signatures := [305,305,305,305,215,210,159,340,345,478,249,257,257,257,257,273,257,289,
      337,308,374,297,226,374,196,159,159,159,267,267,185,175,340,368,208,176,
      321,342,337,220,215,374,185,292,159,159,159,159,159,142,159,154,159,119,
      222,222,119,119,119,129,119,305,310,305,180,175,185,180,124,252,134,273,
      252,191,228,180,257,145,369,369,369,292,215,170,170,287,175,287,215,161,
      175,124,124,124,129,262,262,150,233,175,175,180,180,124,180,134,196,180,
      145,215,220,210,175,175,161,185,124,124,124,129,190,150,205,210,215,136] }
  | .buffer => {
    names := (326843,0x7f094100a9b2de64c4cca30e2fd50cdeeb005e0011e1762720c921b61324812d)
    types := (50243,0xdd61f6f37188125f386fb54eb3f4d1100a5f5d69b91a2778e91a98d8796d3d17)
    boundaries := (6255,0x5a6db64d4e9048aa19c4f70eee3b0ee9aa8eb2384f6426849d38ce7a31b7685f)
    abi := (54806,0x221a045e026a49fcb29020908feb5fbc760bb42ea5ecd9573520745ccd839f17)
    selections := (1226,0x882fb36e35f6daff0ce817e8fe7a2b799ee737ff0772dea9ad843ccbedd73f9d)
    candidates := (1759,0xcb1da61d73132c788e64981e46f0648a6c1d771e9d7a34aa8947a86d96fd5146)
    contracts := (36209,0x9823774b0d1f869cceba31540f17a334b6f04c49903aee4c5215170e473f83ff)
    signatures := [209,324,318,668,537,458,275,275,165,145,155,150,165,145,165,145] }

private def exactBytes (s : Stamp) (bytes : ByteArray) : Bool :=
  s.1 == bytes.size &&
    s.2 == (SourceDigest.digest bytes).data.foldl (fun n b => 256*n + b.toNat) 0

private def fixed (s : Stamp) (label : String) : Read Unit := do
  let c ← get
  skip s.1
  need (exactBytes s (c.bytes.extract c.pos (← get).pos)) label

private def reviewed {α} (s : Stamp) (label : String) (read : Read α) : Read α := do
  let c ← get
  let row ← read
  need (exactBytes s (c.bytes.extract c.pos (← get).pos)) label
  return row

-- The only variable text in the identity table is the independently
-- checked local package key. Preserve all length prefixes. Reject the
-- reserved substitution in the original so it cannot stand for an owner.
private def identities (spans : Identities) (owner : ByteArray) (s : Stamp) : Read Unit := do
  let bytes := (← get).bytes
  let key := keyHex owner
  let marker := String.ofList (List.replicate 64 '!')
  let mut normalized := ByteArray.empty
  for (start,n) in spans do
    let some name := String.fromUTF8? (bytes.extract start (start+n)) | throw "non-UTF8 identity"
    need (!name.contains marker) "reserved identity"
    normalized := normalized ++ bytes.extract (start-4) start ++ (name.replace key marker).toUTF8
  need (exactBytes s normalized) "unreviewed identity table"

-- The first two slots specialize Run on the Placement carrier. The
-- borrowed views have a second type argument. No other specialization,
-- generic retirement, numeric intrinsic or completion is interchangeable.
private def operation (localRun : Bool) (id : Nat) : Read Unit := do
  if localRun then
    let view := id ≥ 7
    need ((← count) == (if view then 2 else 1)) "wrong Run type arity"
    tag 0; need ((← word32) == 492) "wrong Run placement"
    if view then
      tag 0; need ((← word32) == 509) "wrong Run element"
    tag (if view then 15 else 16)
    tag (if id == 5 || id == 7 then 0 else 1)
  else
    emptyLists 1; tag 0
  tag 0

private def boundaries (k : Kind) (scope : ServiceScope) : Read Unit := do
  let spec := catalog k
  let c ← get
  need ((← count) == spec.signatures.length) "wrong boundary count"
  let mut encoded := c.bytes.extract c.pos (c.pos+spec.boundaries.1)
  for (size,i) in spec.signatures.zipIdx do
    let id := i+1
    let some (d,_) := scope.rows[scope.plan.calls.length+i]? | throw "missing boundary"
    need ((← word64) == id) "wrong boundary ID"
    tag 1
    let schema := (← get).pos
    digest
    let start := (← get).pos
    skip d.encoded.size
    need (c.bytes.extract start (← get).pos == d.encoded) "boundary differs from proof scope"
    let localRun := k == .buffer && 5 ≤ id && id ≤ 8
    if localRun then
      need (d.specialized && d.encoded.size == 112 &&
        d.fields.contract == c.bytes.extract schema start) "Run specialization differs from service"
      -- The service and both repeated commitments depend on the local
      -- package. Compare them first. Preserve every other byte, including
      -- the type arguments, execution tags, roles, effects and lifetimes.
      need (start + d.encoded.size ≤ c.pos + encoded.size) "truncated specialization"
      for off in [0,60,111] do
        for j in [0:32] do encoded := encoded.set! (schema-c.pos+off+j) 0
    let before := (← get).pos
    operation localRun id
    need ((← word32) == d.fields.callable && (← word32) == d.fields.machine) "wrong signature"
    let used := (← get).pos - before
    need (used ≤ size) "short declaration"
    skip (size-used)
  need ((← get).pos == c.pos + spec.boundaries.1 && exactBytes spec.boundaries encoded)
    "unreviewed boundary signature"

def image (k : Kind) : Read CliWire.Image := do
  let spec := catalog k
  let (entry,scope,spans) ← storageEnvelope (k == .buffer) 454
  let n := scope.plan.calls.length
  let m := spec.signatures.length
  need (entry == 1 && n == (if k == .metadata then 538 else 130) &&
    scope.rows.size == n+m && decide (CallGraph.WellFormed scope.plan) &&
    scope.plan.boundaries == List.range' 1 m) "wrong declaration roster"
  need (scope.plan.candidates == (k.offers.mergeSort (fun x y => x.2 ≤ y.2)).map (fun (i,t) => (n+i,t))) "unexpected provider plan"
  let some (_,first) := scope.rows[0]? | throw "missing entry"
  let some pkg := first.package | throw "missing project owner"
  need (first.evaluation == ServiceWire.callName (CliWire.nominal (keyHex pkg) "main.omg::entry_start") []) "wrong entry declaration"
  identities spans pkg spec.names
  fixed spec.types "unreviewed types, service graph or authority roots"
  boundaries k scope
  fixed spec.abi "unreviewed ABI or service schema"
  let selections ← reviewed spec.selections "unreviewed selections" (SiteWire.selectionRows spans)
  let calls ← SiteWire.behaviors
  let candidates ← reviewed spec.candidates "unreviewed candidates" (SiteWire.candidatesFor true spans)
  reviewed spec.contracts "unreviewed contract tables" (SiteWire.machineTablesFor true)
  need ((← count) == n && calls.size == n) "incomplete executable roster"
  let code ← SiteWire.descriptionsFor true calls
  let flags := (scope.rows.toList.take n).map fun (d,_) => d.mayBlock
  return ⟨pkg,CallGraph.project scope.plan,flags,⟨selections,candidates⟩,code⟩

def decode? (k : Kind) (pub : ByteArray) : Option CliWire.Image :=
  match (image k).run ⟨pub,0,pub.size,0⟩ with
  | .error _ => none
  | .ok (r,_) => some r

def Fits (k : Kind) (b : ServiceBuild.Project) (ms : List Control.Description) (r : CliWire.Image) : Prop :=
  b.source = k.build ∧ b.local = true ∧ b.directory.toUTF8.size < 2^64 ∧
  r.owner = b.productKey k.product ∧ r.providers.offers = k.offers ∧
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
  obtain ⟨r,_,_,h,_,_,_,owner,_,_,_,code⟩ := exact ok
  obtain ⟨t,_,_,j,_,_,_,owner',_,_,_,code'⟩ := exact again
  cases Option.some.inj (h.symm.trans j)
  exact ⟨owner.symm.trans owner',code.symm.trans code'⟩

#print axioms exact
#print axioms unique

end Omega.Synchronization.Compiler.StorageWire
