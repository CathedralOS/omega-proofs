import PsiCallSource
import PsiSourceDigest

namespace Omega.Synchronization.Compiler.ServiceBuild
open CallSource

inductive UnitName where
  | root | dependency | authority | processExit
  deriving DecidableEq, Repr

structure Plan where
  product : String
  entry : String
  targets : List String
  services : List String
  mainAlias : String
  imports : List UnitName
  shortAliases : Bool
  arrayName : String
  systemName : String
  arrayFirst : Bool
  bindFirst : Bool
  deriving DecidableEq, Repr

-- The package manager gives named local products a nominal identity.
-- The host supplies the canonical parent of build.omg. Do not infer this
-- directory from the image, or use the key as evidence of source contents.
structure Project where
  directory : String
  source : ByteArray

def Project.local (p : Project) : Bool :=
  let parts := p.directory.splitOn "/"
  parts.head? == some "" && !parts.tail.isEmpty && !p.directory.contains '\x00' &&
    parts.tail.all (fun s => !s.isEmpty && s != "." && s != "..")

-- ExternalSourceContext uses the wire encoder (little endian).
-- PackageKey and SourceLineage use big-endian field lengths.
private def field (little : Bool) (s : ByteArray) : ByteArray :=
  let header := (List.range 8).foldl (fun acc i =>
    acc.push (s.size >>> (8 * (if little then i else 7-i))).toUInt8) ByteArray.empty
  header ++ s

def localContext : ByteArray :=
  SourceDigest.digest (field true "omega-external-source-context-v1".toUTF8 ++
    field true "omega-local-project-v1".toUTF8)

def Project.productKey (p : Project) (product : String) : ByteArray :=
  SourceDigest.digest (field false "omega-package-key-identity-v1".toUTF8 ++
    field false product.toUTF8 ++ field false "external-local".toUTF8 ++
    field false localContext ++ field false p.directory.toUTF8)

def Project.owner (p : Project) (b : Plan) : ByteArray := p.productKey b.product

def Project.Bound (p : Project) (b : Plan) (recorded : ByteArray) : Prop :=
  p.local = true ∧ p.directory.toUTF8.size < 2^64 ∧ b.product.toUTF8.size < 2^64 ∧
    recorded = p.owner b

instance (p : Project) (b : Plan) (recorded : ByteArray) : Decidable (p.Bound b recorded) := by
  unfold Project.Bound
  infer_instance

theorem owner_exact {p : Project} {b : Plan} {recorded : ByteArray}
    (ok : p.Bound b recorded) :
    p.local = true ∧ recorded.size = 32 ∧ recorded = p.owner b := by
  obtain ⟨root,_,_,rfl⟩ := ok
  exact ⟨root, SourceDigest.digest_size _, rfl⟩

#guard (Project.mk "/project/samples" .empty).local
#guard ["", "/", "a", "/.", "/a/../b", "/a/", "/a//b", "/a\x00b"].all fun s =>
  !(Project.mk s .empty).local

#print axioms owner_exact

def platforms := ["linux_x86_64","linux_arm64","windows_x86_64","windows_arm64",
  "macos_x86_64","macos_arm64","alpha_bootstrap"]
def output := ["StandardOutput","ProcessExit"]
def streams := ["StandardInput","StandardOutput","ProcessExit"]

def Allowed (p : Plan) : Prop :=
  identifier p.product = true ∧ p.entry ∈ ["entry_start","main"] ∧
  p.mainAlias ∈ ["app","program"] ∧ p.arrayName ∈ ["allowed","system_reach","streams"] ∧
  p.systemName ∈ ["system","adapter"] ∧
  (p.shortAliases = true → p.arrayName ≠ "streams") ∧
  "linux_x86_64" ∈ p.targets ∧ p.targets.Nodup ∧ (∀ t ∈ p.targets, t ∈ platforms) ∧
  p.services.Nodup ∧ p.imports.Nodup ∧
  ((p.services = ["ProcessExit"] ∧
    p.imports.Perm [.root,.dependency,.processExit]) ∨
   ((p.services.Perm streams ∨ p.services.Perm output) ∧
    p.imports.Perm [.root,.dependency,.authority,.processExit]))

instance (p : Plan) : Decidable (Allowed p) := by unfold Allowed; infer_instance

private abbrev Tokens := List String

private def useTokens (p : Plan) : UnitName → Tokens
  | .root => ["use","main",".","omg","as",p.mainAlias,";"]
  | .dependency => ["use","{","omega","}","/","build","/","dependency",".","omg",";"]
  | .authority => ["use","{","omega","}","/","language","/","core","/","authority","/",
      "process_authority",".","omg"] ++ (if p.shortAliases then ["as","streams"] else []) ++ [";"]
  | .processExit => ["use","{","omega","}","/","language","/","core","/","process","/",
      "process_exit",".","omg"] ++ (if p.shortAliases then ["as","process"] else []) ++ [";"]

private def serviceTokensFor (p : Plan) (s : String) : Tokens :=
  let owner := if s = "ProcessExit" then (if p.shortAliases then "process" else "process_exit")
    else (if p.shortAliases then "streams" else "process_authority")
  ["Build","::","service","::","<","|",owner,"|","::",s,">","(","builder",")"]

-- The length is computed from the exact ordered service expressions.
-- The same names must occur in the definitions and the single add call.
private def dependency (p : Plan) : Tokens :=
  let system := ["let",p.systemName,":","DependencyDescription","=","|","dependency","|","::",
    "from_source","(","Source","::","Bundled","{","name",":","\"system\"","}",")",";"]
  let array := ["let",p.arrayName,":","[","BoundaryServiceReference",";",toString p.services.length,
    "]","=","["] ++ ((p.services.map (serviceTokensFor p)).intersperse [","]).flatten ++ ["]",";"]
  (if p.arrayFirst then array ++ system else system ++ array) ++
    ["_","=","|","dependency","|","::","add","(","builder",",",p.systemName,",","@",
     p.arrayName,"[","..","]",")",";"]

def render (p : Plan) : List String :=
  let binds := p.targets.flatMap fun t =>
    ["Build","::","bind","(","builder",",",t,"::","ProgramEntry",",","|",p.mainAlias,"|","::",
     p.entry,")",";"]
  p.imports.flatMap (useTokens p) ++ ["machine","build","(","builder",":","@","mutable","BuildPlan",
    ")","{","builder",".","product","=","BuildProduct","::","Application","{","name",":",
    "\"" ++ p.product ++ "\"","}",";"] ++
    (if p.bindFirst then binds ++ dependency p else dependency p ++ binds) ++ ["}"]

-- Lookahead only proposes a shape. No token is authorized by this pass.
private def after (key : String) : Tokens → List Tokens
  | [] => []
  | x :: xs => if x = key then xs :: after key xs else after key xs

private def unitName (ts : Tokens) : Option UnitName := do
  if ts.head? = some "main" then return .root
  if ts[4]? = some "build" then return .dependency
  match ts[8]? with
  | some "authority" => return .authority
  | some "process" => return .processExit
  | _ => none

private def propose (ts : Tokens) : Option Plan := do
  let imports ← (after "use" ts).mapM unitName
  let binds := after "bind" ts
  let targets ← binds.mapM (·[3]?)
  let binding ← binds.head?
  let mainAlias ← binding[8]?
  let entry ← binding[11]?
  let quoted ← (← (after "name" ts).head?)[1]?
  let calls := after "service" ts
  let services ← calls.mapM (·[6]?)
  let first ← (← calls.head?)[3]?
  let [a,b] := after "let" ts | none
  let arrayFirst := a[2]? == some "["
  let arrayName ← (if arrayFirst then a else b).head?
  let systemName ← (if arrayFirst then b else a).head?
  return ⟨((quoted.drop 1).dropEnd 1).toString, entry, targets, services, mainAlias,
    imports, first == "streams" || first == "process", arrayName, systemName, arrayFirst,
    decide (ts.idxOf "bind" < ts.idxOf "let")⟩

def extract (src : ByteArray) : Option Plan := do
  let ts ← serviceTokens src
  let p ← propose ts
  if Allowed p ∧ ts = render p then some p else none

theorem extract_exact {src p} (ok : extract src = some p) :
    Allowed p ∧ serviceTokens src = some (render p) := by
  obtain ⟨ts, read, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨plan, _, done⟩ := Option.bind_eq_some_iff.mp rest
  split at done
  next checked =>
    cases done
    exact ⟨checked.1, read.trans (congrArg some checked.2)⟩
  · contradiction

theorem services_exact {src p} (ok : extract src = some p) :
    "linux_x86_64" ∈ p.targets ∧ p.targets.Nodup ∧ p.services.Nodup ∧
    "ProcessExit" ∈ p.services ∧
      (p.services = ["ProcessExit"] ∨
       (p.services.length = 2 ∧ ∀ s, s ∈ p.services ↔ s ∈ output) ∨
       (p.services.length = 3 ∧ ∀ s, s ∈ p.services ↔ s ∈ streams)) := by
  obtain ⟨_, _, _, _, _, _, linux, unique, _, once, _, kinds⟩ := (extract_exact ok).1
  refine ⟨linux, unique, once, ?_⟩
  rcases kinds with ⟨single, _⟩ | ⟨triple | pair, _⟩
  · exact ⟨by simp [single], .inl single⟩
  · exact ⟨triple.mem_iff.mpr (by decide), .inr (.inr ⟨triple.length_eq, fun _ => triple.mem_iff⟩)⟩
  · exact ⟨pair.mem_iff.mpr (by decide), .inr (.inl ⟨pair.length_eq, fun _ => pair.mem_iff⟩)⟩

-- The compiler still validates the product file and service installation.
-- These controls exercise just the literal Build selection boundary.
private def exampleBuild := r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
machine build(builder: @mutable BuildPlan) {
  builder.product = BuildProduct::Application { name: "demo" };
  let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
  let allowed: [BoundaryServiceReference; 3] = [
    Build::service::<|process_authority|::StandardInput>(builder),
    Build::service::<|process_authority|::StandardOutput>(builder),
    Build::service::<|process_exit|::ProcessExit>(builder)
  ];
  _ = |dependency|::add(builder, system, @allowed[..]);
  Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
}"#

private def outputBuild :=
  (exampleBuild.replace "; 3]" "; 2]").replace
    "Build::service::<|process_authority|::StandardInput>(builder)," ""

#guard (extract outputBuild.toUTF8).map Plan.services = some output
#guard (extract (outputBuild.replace "StandardOutput" "StandardInput").toUTF8).isNone
#guard (extract (outputBuild.replace "StandardOutput" "ProcessExit").toUTF8).isNone
#guard (extract exampleBuild.toUTF8).map Plan.services = some streams
#guard (extract (exampleBuild ++ " machine other() {}").toUTF8).isNone
#guard [("as app","as other"), ("as app","as program"), ("@allowed","@streams"),
    ("system, @","adapter, @"), ("linux_x86_64","linux_arm64"), ("[..]","[. .]"),
    ("; 3]","; 2]"), ("StandardOutput","StandardInput"), ("ProcessExit","ProcessArguments"),
    ("|process_exit|","|process_authority|"), ("process_exit.omg","exit_shim.omg"),
    ("main.omg","other.omg"), ("use main","use other.omg; use main")].all fun (a,b) =>
      (extract (exampleBuild.replace a b).toUTF8).isNone

#print axioms extract_exact
#print axioms services_exact

end Omega.Synchronization.Compiler.ServiceBuild
