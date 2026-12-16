import PsiExitBytes

namespace Omega.Synchronization.Compiler.ServiceWire
open ExitWire

-- A fixed reviewed Linux console installation and the smaller exit-only
-- installation. The former has seven public console methods, two exits
-- and four direct host methods. Use the same signature ordinals for all three root selections.
inductive Profile where
  | exit | console | output
  deriving DecidableEq, Repr

def Profile.roles : Profile → List Nat
  | .exit => [8, 9]
  | .console | .output => List.range' 1 13

def Profile.services : Profile → List String
  | .exit => ["ProcessExit"]
  | .output => ["ProcessExit", "StandardOutput"]
  | .console => ["ProcessExit", "StandardInput", "StandardOutput"]

def Profile.publicExit : Profile → Nat
  | .exit => 1
  | .console | .output => 8

def methods := ["write_line", "write", "read_line", "read_byte", "write_byte",
  "read_stdin_bytes", "write_stdout_bytes", "exit_process", "ProcessExitPrimitive",
  "read", "write", "read_slice", "write_slice"]

-- The key belongs to the reviewed console package under examples/construction-host.
-- No other system package, even with the same method names, inherits this policy.
def consoleKey := "2f377f5035f9b10cfbf6c5a63ce58fdc0f1c200830ba4c72d10e25061866d51e"

def Profile.packageKey (p : Profile) :=
  if p != .exit then consoleKey
  else "0b219315122692284eff6e657a11ca62c349fa7a95ff6fa531640c188010cdda"

private def consoleOwner (io : Bool) :=
  if io then "console.omg::LinuxX86ConsoleIo" else "console.omg::Console"

private def packagePath (name : String) :=
  "nominal(package-owner(32:" ++ consoleKey ++ "),path(" ++ name ++ "))"

private def owner : Nat → String
  | 8 => "nominal(toolchain-source-owner(32:92061da4699b6532829b5215b90b9fce96d0d1f121faca3fd055c3a5e20ebb57),path(ProcessExit))"
  | 9 => "nominal(toolchain-source-owner(32:b8c68288c8fd24f523289e866f050c2828f506d000cb65fd9b98dbf6900b46b2),path(ProcessExitPrimitive))"
  | k => packagePath (consoleOwner (k ≥ 10))

private def named (name : String) := "nominal(toolchain-owner,path(" ++ name ++ "))"

private def symbol (k : Nat) :=
  if k == 8 then named "ProcessExit::exit_process"
  else if k == 9 then named "ProcessExitPrimitive"
  else packagePath (consoleOwner (k ≥ 10) ++ "::" ++ methods[k-1]?.getD "")

private def escape (s : String) : String :=
  ((s.replace "(" r#"\("#).replace ")" r#"\)"#).replace "," r#"\,"#

def traitName (s : String) :=
  "trait-application(declaration(" ++ escape s ++ "),arguments(),lifetimes())"

private def arguments (k : Nat) : List String :=
  let val := "parameter(mutable(no),const(no),named(name(i32)))"
  let u := "parameter(mutable(no),const(no),named(name(u64)))"
  let buf := "parameter(mutable(yes),const(no),ref-mut(named(name(i32))))"
  let src := "parameter(mutable(no),const(no),ref(slice(named(name(u8)))))"
  let dst := "parameter(mutable(yes),const(no),ref-mut(slice(named(name(u8)))))"
  match k with
  | 1 | 2 | 7 => [src]
  | 3 | 6 => [dst]
  | 4 => []
  | 5 | 8 | 9 => [val]
  | 10 | 11 => [val,buf,u]
  | 12 => [val,dst]
  | _ => [val,src]

def callHead (name : String) := "named-callable(path(" ++ escape name ++ "),parameters("

def callName (name : String) (args : List String) :=
  callHead name ++ escape (String.intercalate "," args) ++ "),result-dispatch())"

private def callable (k : Nat) := callName (symbol k) (arguments k)

-- Exact declaration and contract bytes of the reviewed policy. We only
-- use equality. No digest is assumed injective or used to select code.
private def serviceDigest (k : Nat) : Nat :=
  if k < 8 then 0x536e550ca6d90ccc3e696750b67370d6d32f74eaa914d4263d4b08d1d01088cf
  else if k < 10 then 0x4d22db78ff0d342a568e8fad11a63747cd34a6697219335d23814da49c385e13
  else 0x001abdfd6dbfb6ef3164d862c0c1797673f07ad48a886b98ab077eab04608620

private def contractDigest : Nat → Nat
  | 1 => 0x4eefdb41805c2afdb359161619bb0fe0d00eb470a60fbd946a7bc5e423979532 -- write_line
  | 2 => 0xb8cd81f6bd9e46ce661882c59964544eae0fd93433f4f081805e94955831d21f -- write
  | 3 => 0xfcf1d1bdfa0882968d4c0aa74572505b6c74f338fa7b39239b734bc3c14ba3ac -- read_line
  | 4 => 0xb6348d04ca04c99c28b39e7e62da5dc10952a1a48d003e4d2d23d6f0cbd18383 -- read_byte
  | 5 => 0x99d2010d48d4ffa5f1d51d9eac3c4524c8aeaa7c2462cfae5ce414da31e4c1b6 -- write_byte
  | 6 => 0x5ac0dd56377a9596902f082ebc0e8cb0852c282189db3575b17baf80d60118de -- read_stdin_bytes
  | 7 => 0x2f8c0e99ae957a49c999846b5432273e84040be69b78e513d52293eab2dbd586 -- write_stdout_bytes
  | 8 => 0x62ea5496f3278113a49752357477403406d3f3bc6b679cfd9bbce83923a454d4 -- ProcessExit
  | 9 => 0xeaced97e260702a57456e9004303d1f654edddfb4953407055c7e2aa61441eed -- ProcessExitPrimitive
  | 10 => 0x56c5372da71d2c9b4504048eab98ecb166630d386a27ec6f2dfc5a3984357c74 -- read
  | 11 => 0x5c0ee65603f48fd3e0742e103860a04192afa65f54e14f93a226278ba449c5cd -- write
  | 12 => 0x335a51462473fb6efe9960229f645cf27050cf79a320fa245dc440c1f2c59f14 -- read_slice
  | 13 => 0xe0030d4977d6be5e82e8e9186321b4e7dc9d450d40153e913711c1285f4243a1 -- write_slice
  | _ => 0

private def key : Read Nat := do
  let mut n := 0
  for _ in [0:32] do n := 256 * n + (← byte)
  return n

def nameAt (spans : Identities) (id : Nat) : Read String := do
  let some (pos,n) := spans[id]? | throw "unknown identity"
  let some name := String.fromUTF8? ((← get).bytes.extract pos (pos+n)) |
    throw "bad identity encoding"
  return name

private def exactId (spans : Identities) (s : String) : Read Nat := do
  let i ← word32
  need ((← nameAt spans i) == s) "unexpected declaration name"
  return i

private def index (n : Nat) : Read Unit := do need ((← word32) == n) "unexpected index"
private def number (n : Nat) : Read Unit := do need ((← word64) == n) "unexpected ID"
private def singleton (n : Nat) : Read Unit := do index 1; number n

private def signed32 : Read Unit := do
  tag 2; tag 1; need ((← word16) == 32) "expected i32"

private def parameters (k : Nat) : Read Unit := do
  match k with
  | 4 => emptyLists 2
  | 5 | 8 | 9 => index 1; tag 0; index 1; signed32
  | 10 | 11 =>
    index 3; tag 0; tag 1; tag 0
    index 2; signed32; tag 2; tag 2; need ((← word16) == 64) "expected u64"
  | 12 | 13 => index 2; tag 0; tag 1; index 1; signed32
  | _ => index 1; tag 1; index 0
  index 0 -- no crash routes
  if [4,5,8,9].contains k then index 0
  else
    index 1; number 1; index 0; nonzero
    tag 1; tag (if [1,2,7,13].contains k then 2 else 3) -- shared or mutable
    emptyLists 3 -- no qualifications

private def result (k : Nat) : Read Unit := do
  match k with
  | 1 | 2 | 5 => tag 0
  | 10 | 11 | 12 | 13 =>
    tag 1; tag 2; tag 1; need ((← word16) == 64) "expected i64"; number 0
  | _ => tag 2; nonzero; tag 2; emptyLists 2
  index 0; tag 1; index 0 -- reference regions and lifetimes
  emptyLists 5 -- requires, qualifications, membership and scalar domains

-- PSITERM 325 structural_signature_wire.rs and terms/{proposition,scalar}.rs.
-- Read one scalar requirement (a three-row postorder conjunction) and no
-- ensures. Return the only matching slot in the scoped 13-boundary profile.
-- StandardError has its own descriptor. Keep it distinct from input
-- and output even when the scalar predicate and view bound coincide.
private def descriptorPredicate (errorStream : Bool) : Read (Nat × Bool) := do
  need ((← word32) == 1 && (← word32) == 3) "expected one console conjunction"
  tag 4 -- Equal(Value(1, i32), Integer(i32, descriptor))
  need ((← word32) == 1) "expected one console descriptor term"
  tag 1; need ((← word64) == 1) "wrong descriptor argument"
  tag 2; tag 1; need ((← word16) == 32) "expected descriptor i32"
  need ((← word32) == 1) "expected one descriptor literal"
  tag 3; tag 1; need ((← word16) == 32) "expected descriptor literal i32"
  tag 1
  let descriptor ← word64
  need ((if errorStream then descriptor == 2 else descriptor ≤ 1) && (← word64) == 0) "unsupported console descriptor"
  tag 6 -- LessOrEqual(Value(2, u64) or ViewExtent(1, [], u64), bound)
  need ((← word32) == 1) "expected one length term"
  let term ← byte
  match term with
  | 1 =>
    need ((← word64) == 2) "wrong length argument"
    tag 2 -- scalar integer
  | 36 =>
    need ((← word64) == 1) "wrong view root"
    emptyLists 1 -- whole view
  | _ => throw "unsupported console length expression"
  tag 2; need ((← word16) == 64) "expected length u64"
  need ((← word32) == 1) "expected one length bound"
  tag 3; tag 2; need ((← word16) == 64) "expected length bound u64"
  tag 2
  let bound := if term == 1 then 4 else 0x7ffff000
  need ((← word64) == bound && (← word64) == 0) "wrong console length bound"
  tag 7 -- conjunction with exactly the preceding children in order
  need ((← word32) == 2 && (← word32) == 0 && (← word32) == 1) "bad conjunction"
  emptyLists 1 -- scalar ensures
  return (descriptor, term == 36)

private def consolePredicatesFor (id : Nat) : Read Unit := do
  let (descriptor,view) ← descriptorPredicate false
  need ((if view then 12 else 10) + descriptor == id) "wrong console predicate for boundary"

def errorPredicates (view : Bool) : Read Unit := do
  need ((← descriptorPredicate true) == (2,view)) "wrong standard error predicate"

-- The two-service root still declares StandardInput after the platform
-- services. Its methods require service 6, outside both selected roots.
def inputRoles := [3,4,6,10,12]

def demand (p : Profile) (role : Nat) : Nat :=
  if role == 8 || role == 9 then 1
  else if inputRoles.contains role then (if p == .output then 6 else 2)
  else if p == .output then 2 else 3

-- The executable contains a second account of the providers. Resolve
-- every identity against the same immutable table as the declarations.
structure Selection where
  target : String
  schema : String
  application : String
  declaration : String
  provider : String
  specialization : Option String
  owner : String
  custodian : String
  deriving DecidableEq, Repr

structure Candidate where
  boundary : Nat
  requirement : String
  sourceRequirement : String
  application : String
  receiving : String
  provider : String
  declaration : String
  callable : String
  sourceCallable : String
  owner : Option String
  machine : Nat
  parameters : List (Nat × Nat × Nat × Nat)
  refinement : List (Nat × Nat)
  ceiling : List Nat
  deriving DecidableEq, Repr

structure Providers where
  selections : List Selection
  candidates : List Candidate
  deriving DecidableEq, Repr

def Providers.offers (r : Providers) := r.candidates.map fun c => (c.boundary,c.machine)

def Profile.offers (p : Profile) : List (Nat × Nat) :=
  (List.range' 1 p.publicExit).map fun k => (k,k+1)

private def providerPath (exit : Bool) :=
  if exit then "process_exit.omg::NativeProcessExit" else "console.omg::LinuxX86Console"

private def owned (p : Profile) (path : String) :=
  "nominal(package-owner(32:" ++ p.packageKey ++ "),path(" ++ path ++ "))"

private def selection (p : Profile) (exit : Bool) : Selection :=
  let path := providerPath exit
  let pkg := "package:" ++ p.packageKey ++ "::"
  let schema := if exit then "toolchain::ProcessExit" else pkg ++ consoleOwner false
  let application := traitName (if exit then named "ProcessExit" else packagePath (consoleOwner false))
  ⟨"linux_x86_64",schema,application,owned p path,pkg ++ "conformance(" ++ path ++ ")",
    none,p.packageKey,p.packageKey⟩

-- The public exit is slot one in the exit-only profile, role eight in
-- both console profiles. Scalar arguments have no structural refinements.
private def candidate (p : Profile) (entry : Nat × Nat) : Candidate :=
  let exit := entry.1 == p.publicExit
  let k := if exit then 8 else entry.1
  let selected := selection p exit
  let name := providerPath exit ++ "::" ++ methods[k-1]?.getD ""
  let fn := callName (owned p name) (arguments k)
  let slice := [1,2,3,6,7].contains k
  let ref := if inputRoles.contains k then 3 else 2
  ⟨entry.1,callable k,callable k,selected.application,selected.application,
    selected.provider,selected.declaration,fn,fn,some p.packageKey,entry.2,
    if slice then [(0,ref,1,ref)] else [],if slice then [(0,0)] else [],[demand p k]⟩

-- The ordinary exit SDK publishes the active target first, followed
-- by the remaining Build bindings. The reviewed console adapter selects
-- only Linux. Inactive bindings must never add an executable candidate.
def expectedProviders (p : Profile) (targets : List String) : Providers :=
  let active := selection p true
  let rest := if p == .exit then
      (targets.filter (· != active.target)).map fun t => { active with target := t }
    else [selection p false]
  ⟨active :: rest, p.offers.map (candidate p)⟩

theorem provider_pairs (p : Profile) (targets : List String) :
    (expectedProviders p targets).offers = p.offers := by
  simp [expectedProviders, Providers.offers, candidate, Function.comp_def]

#print axioms provider_pairs

structure Row where
  id : Nat
  mayBlock : Bool
  input : Nat
  completion : Bool
  requirement : Option Nat
  deriving DecidableEq, Repr

def keyHex (bytes : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  bytes.data.foldl (fun s b =>
    (s.push digits[b.toNat / 16]!).push digits[b.toNat % 16]!) ""

private def providerContract (p : Profile) (id : Nat) : Nat :=
  if p == .exit then 0x7d9cbb5837df8fd00fb0e7f291f29b79a18f443af61ee87c34a56b1ae4d0563a
  else match id with
    | 1 => 0x373fa9044db2c685a72640a9cb77eb2b6c4d01cfb420a6f27dbf9924298883c8
    | 2 => 0xafde89ecd073f854ae172696cb889839d8dc658279c192abbf6eed64856e52ad
    | 3 => 0xd7a5d3580eb3f7f16387641a260b6fe0b8a1947bfa571a72c3a4d35f3441c8a4
    | 4 => 0x5953d140422b9e3845b82a143b8ecd10b6d8ffa7b072ab2c7587394767cba336
    | 5 => 0x7fee2df5ae398a6c49850d9dce3ff2476f46abf33e962bbf3e7a5c07e3608c30
    | 6 => 0xc698be7ebe9e060914d2735ee5a2a622078ed3458a59ad0589d4ab300208832b
    | 7 => 0xc96b28a481c97bc5075372e379672372ce9c879e9f2068a8d197314d8b1ddca3
    | _ => 0x8c06e8cbe45f3bc61b6f31a9a575de41cd2145e10ec835f79b7816a61df2c827

-- Match the semantic declaration, owner, state and callable, not just
-- the short label emitted in the publication. An entry comes from main.
private def checkMachine (spans : Identities) (p : Profile) (id : Nat)
    (row : ScopeDecl × ScopeHeader) : Read Unit := do
  let (decl,hdr) := row
  let some bytes := hdr.package | throw "machine without package"
  let package := keyHex bytes
  let entry := id == 1
  let k := if p == .exit then 8 else id-1
  let method := if entry then "entry" else methods[k-1]?.getD ""
  let path := if entry then "main.omg::entry_start"
    else if k == 8 then "process_exit.omg::NativeProcessExit::exit_process"
    else "console.omg::LinuxX86Console::" ++ method
  let nominal := fun name => "nominal(package-owner(32:" ++ package ++ "),path(" ++ name ++ "))"
  let fn := callName (nominal path) (if entry then [] else arguments k)
  let semantic := "package:" ++ package ++ "::declaration(path(" ++ path ++ ")," ++ fn ++ ")"
  need (hdr.eligible && hdr.supplied && !decl.specialized && hdr.evaluation == fn)
    "wrong machine header"
  need ((← nameAt spans decl.fields.machine) == nominal path &&
        (← nameAt spans decl.fields.state) == nominal (path ++ "::" ++ method) &&
        (← nameAt spans decl.fields.semantic) == semantic &&
        (← nameAt spans decl.fields.callable) == fn) "wrong semantic machine"
  if !entry then
    need (package == p.packageKey) "wrong provider package"
    let digest := decl.fields.contract.data.foldl (fun n b => 256*n+b.toNat) 0
    need (digest == providerContract p (id-1) && decl.mayBlock == [3,4,6].contains k)
      "wrong provider contract"

private def checkBoundary (spans : Identities) (k : Nat)
    (row : ScopeDecl × ScopeHeader) : Read Unit := do
  let (decl,hdr) := row
  let tool := k == 8 || k == 9
  let method := methods[k-1]?.getD ""
  let role := if k == 8 then "ProcessExit::exit_process" else if k == 9 then method
    else consoleOwner (k ≥ 10) ++ "::" ++ method
  let prefixName := if tool then "toolchain" else "package:" ++ consoleKey
  let semantic := prefixName ++ "::declaration(path(" ++ role ++ ")," ++ callable k ++ ")"
  let state := if k == 8 then (owner k).replace "ProcessExit)" "ProcessExit::exit_process)"
    else if k == 9 then (owner k).replace "ProcessExitPrimitive)" "ProcessExitPrimitive::entry)"
    else symbol k
  need (!hdr.eligible && !hdr.supplied && hdr.evaluation == method &&
        hdr.package.map keyHex == (if tool then none else some consoleKey))
    "wrong boundary header"
  need ((← nameAt spans decl.fields.state) == state &&
        (← nameAt spans decl.fields.semantic) == semantic) "wrong semantic boundary"

private def signature (spans : Identities) (k : Nat) (decl : ScopeDecl) : Read (Row × Nat) := do
  let id ← word64
  tag 1 -- complete checked declaration
  need ((← key) == serviceDigest k) "wrong declaring service"
  let start ← get
  let machine ← exactId spans (owner k)
  ident; ident -- state and semantic declaration
  index (arguments k).length
  for _ in arguments k do ident
  let name ← exactId spans (callable k)
  ident -- result type
  need ((← key) == contractDigest k) "wrong method contract"
  tag 0 -- cannot suspend
  let mayBlock ← flag
  tag 0 -- no extensions
  need (start.bytes.extract start.pos (← get).pos == decl.encoded)
    "scope and boundary declarations disagree"
  index 0 -- no method arguments
  let mut pos := 0
  let mut requirement := none
  if k == 9 then
    tag 10; tag 0 -- hosted process exit
    pos := (← get).pos
    requirement := some (← word64)
  else tag 0 -- provider
  tag 0 -- no numeric intrinsic
  index name; index machine
  tag 0; tag (if k == 9 then 0 else 1)
  let completion ← flag
  tag 1; tag 0 -- unconditional, no attachment
  parameters k
  result k
  if k ≥ 10 then consolePredicatesFor k else emptyLists 2
  emptyLists 3 -- reference outputs, local roots, content guarantees
  index 1
  let input ← word64
  tag 0 -- no installation-bound reach
  if k == 9 then tag 0
  else
    tag 1
    number (if k == 8 then 1 else if k < 8 then 7 else 8)
  singleton input -- published service ceiling
  index 0 -- no synchronous entries
  return (⟨id,mayBlock,input,completion,requirement⟩, pos)

def expected (p : Profile) : List Row :=
  p.roles.zipIdx.map fun (k,i) => ⟨i+1, inputRoles.contains k, demand p k,
    k == 8 || k == 9, if k == 9 then some p.publicExit else none⟩

structure Reading where
  entry : Nat
  entryOwner : ByteArray
  references : List Nat
  flags : List Bool
  candidates : List (Nat × Nat)
  services : List String
  declarations : List Row
  countPos : Nat
  requirementPos : Nat
  deriving DecidableEq

-- Include non-root services, owner namespaces and inherited capabilities.
-- The bundled exit-only profile and the reviewed console package publish
-- their target markers in different namespaces.
private def hierarchy (p : Profile) : List (Nat × String × List Nat) :=
  let target := fun name => match p with
    | .console | .output => named ("targets::linux_x86_64::" ++ name)
    | .exit => "nominal(package-owner(32:" ++ p.packageKey ++ "),path(targets/linux_x86_64/entry.omg::" ++ name ++ "))"
  let n := p.services.length
  let platform := [named "ProgramStorageEntry", target "LinuxX86_64PhysicalEntry",
    target "LinuxX86_64Application"]
  let extra := (if p == .output then [named "StandardInput"] else []) ++
    (if p == .exit then [] else [packagePath (consoleOwner false), packagePath (consoleOwner true)])
  (p.services.map named ++ platform ++ extra).zipIdx.map fun (name,i) =>
    (i+1, traitName name, if i == n+2 then [n+1,n+2] else [])

def observeWithNames (p : Profile) : Read (Reading × Identities) := do
  let (entry, scope, spans) ← if p == .output then outputEnvelope else serviceEnvelope
  let n := scope.rows.size - p.roles.length
  need (p.publicExit < n) "missing provider machines"
  let machines := (List.range' 1 n).map fun id => (id,1,id)
  let boundaries := (List.range' 1 p.roles.length).map fun id => (n+id,2,id)
  need (scope.plan.callables == boundaries ++ machines) "wrong declaration mapping"
  for i in [0:p.publicExit+1] do
    let some row := scope.rows[i]? | throw "missing service machine"
    checkMachine spans p (i+1) row
  -- checkMachine above checks the same first row against every repeated
  -- entry identity. Retain its raw owner for the Build comparison.
  let some (_,header) := scope.rows[0]? | throw "missing entry row"
  let some owner := header.package | throw "missing entry owner"
  need (owner.size == 32 && owner.data.any (· != 0)) "invalid entry owner"
  let flags := (scope.rows.toList.take n).map fun (decl,_) => decl.mayBlock
  let (rows, roots) ← structuralWithServices (p != .exit) (if p == .output then spans else #[])
  let graph ← rows.mapM fun (id,i,parents) => do pure (id, ← nameAt spans i, parents)
  need (graph == hierarchy p) "wrong service hierarchy"
  need (roots == List.range' 1 p.services.length) "different root services"
  let services := (graph.take roots.length).map fun (_,name,_) => name
  let countPos := (← get).pos
  index p.roles.length
  let mut declarations := []
  let mut pos := 0
  for (k,i) in p.roles.zipIdx do
    let some declaration := scope.rows[n+i]? | throw "missing boundary declaration"
    checkBoundary spans k declaration
    let (row,offset) ← signature spans k declaration.1
    declarations := row :: declarations
    if k == 9 then pos := offset
  return (⟨entry, owner, scope.plan.boundaries, flags, scope.plan.candidates, services,
    declarations.reverse, countPos, pos⟩, spans)

def observe (p : Profile) : Read Reading := Prod.fst <$> observeWithNames p

def Fits (p : Profile) (r : Reading) : Prop :=
  r.references = List.range' 1 p.roles.length ∧
  r.services = p.services.map (traitName ∘ named) ∧
  r.declarations = expected p

instance (p r) : Decidable (Fits p r) := by unfold Fits; infer_instance

def decode? (p : Profile) (b : ByteArray) : Option Reading := do
  let .ok (r,_) := (observe p).run ⟨b,0,b.size,0⟩ | none
  if Fits p r then some r else none

theorem exact {p b r} (ok : decode? p b = some r) :
    (∃ stop, (observe p).run ⟨b,0,b.size,0⟩ = .ok (r,stop)) ∧ Fits p r := by
  unfold decode? at ok
  split at ok
  next _ stop read =>
    split at ok
    next h => cases ok; exact ⟨⟨stop,read⟩,h⟩
    · contradiction
  · contradiction

#print axioms exact
end Omega.Synchronization.Compiler.ServiceWire
