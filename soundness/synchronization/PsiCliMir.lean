import PsiCliFlow

namespace Omega.Synchronization.Compiler.CliMir
open CliFlow ArgumentInstallation

-- The program and runtime are separate crates. This is the complete
-- ordered directory of the receiver slice, including both callees of the
-- application output match and the two serial owner methods.
def directory := [
  "commands::run::run","execute_prepared_project","psi_cases","psi::execute","contained::execute",
  "retained_image::execute","retained_image::execute_sliced","retained_image::execute_streaming",
  "execute_profiled","execute","execute_sliced","execute_streaming","execute_installed",
  "execute_installed_streaming","execute_installed_mode","execute_installed_with_analysis_mode",
  "serial::prepare","serial::invoke"]

def files : List Stamp := [
  ("source-rust/subsystems/compiler/psi/semantics/src/supply/logical_providers/logical_providers.rs",18472,
    0x3261cda660c4974e3b57f3ccee2a60348fa7738c3f378d14bdb15cc4bfb269a1),
  ("source-rust/subsystems/compiler/psi/execution-inputs/providers/logical_reach.rs",31803,
    0x39c5acba88098bde410d41ea5204ce87cd78f25a668d664b6b97fe292eb44a3e),
  ("source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/execution.rs",14429,
    0x48bc391544e9fd7367e93e482268d55480f3f9a6456143886a40496a9b31e220),
  ("source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/providers/provider_execution_inputs.rs",19770,
    0x790e967008805b79f503d547d61f3c20ab5c3c055d6a6cfa27a3cd6acd8e01c1),
  ("source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/calling_policy_plans/selected_policies.rs",22513,
    0x07e77ce3fb89e069549e0f83180adc3a0c7194ac54fa58b9f90492ef34276174),
  ("source-rust/subsystems/compiler/psi-to-code/representations/admitted-native-inputs/host-providers/src/lib.rs",7462,
    0x7bed862a3df3e530f3df3db0565926d18f0b92e8c25f446b6eef9a290ffda536),
  ("source-rust/application/src/execution/contained.rs",5255,
    0x2479f4a467dfcf0249ec6476fb073ac771b06ff4f658f179808ad3883676a001),
  ("source-rust/application/src/commands/run/run.rs",10489,
    0x052ab6ebcc56fe6c6b13eecce0489ffd9b2c8192872089deb03087f18a6c46b2),
  ("source-rust/application/src/main.rs",6075,
    0xc7c9bfaebafda934ee8b5a2862373610677ce1f26f0e417d8ee764c5c5142df8)]

def compiled : Stamp := ("PSISYNC-CLI-MIR.tsv",95671,
  0xcf5cec43b3b3fad929b96cce3242d782c00fb75b75d12ef994847b4583dcd7fc)

private def target (s : String) : Option Nat := do
  guard (s.startsWith "bb")
  let n ← (s.drop 2).toString.toNat?
  guard (n < 1000 && s == s!"bb{n}")
  return n

-- Fail on new terminators. A cleanup block is an ordinary successor.
-- 'unwind continue' propagates out of this frame, and 'terminate' stops.
def successors (s : String) : Option (List Nat) := do
  if ["return;","unreachable;","resume;"].contains s then return []
  let some tail := (s.splitOn " -> ").getLast? | none
  guard (tail != s && tail.endsWith ";")
  let body := (tail.dropEnd 1).toString
  if body.startsWith "bb" then return [← target body]
  guard (body.startsWith "[" && body.endsWith "]")
  let mut dest := []
  for arm in ((body.drop 1).dropEnd 1).toString.splitOn ", " do
    if arm == "unwind terminate(cleanup)" || arm == "unwind continue" then continue
    let [kind,pc] := arm.splitOn ": " | none
    guard (["return","unwind","otherwise"].contains kind || kind.toNat?.isSome)
    dest := (← target pc) :: dest
  return dest.reverse

private def callee (term : String) : Option String := do
  let [_lhs,rhs] := term.splitOn " = " | none
  let name ← (rhs.splitOn "(").head?
  match name with
  | "serial::Invocation::<'_, '_>::invoke" => return "serial::invoke"
  | "serial::Invocation::<'_, '_>::prepare" => return "serial::prepare"
  | "TerminalInstance::<'_, '_>::invoke" => return "guest"
  | other => return (other.dropPrefix "terminal_runtime::").toString

structure Blocks where
  graph : Graph
  terms : Std.HashMap Nat String
  locals : Std.HashMap Nat (List String)

-- Overapproximate calls by retaining every continuation, including
-- unwind, and also entering each relevant callee. A local label is
-- meaningful only within its enclosing function.
def parse (text : String) : Option Blocks := do
  let mut names := []
  let mut fnIndex := 0
  let mut index := 0
  let mut edges := []
  let mut terms : Std.HashMap Nat String := {}
  let mut locals : Std.HashMap Nat (List String) := {}
  let mut effects := []
  for line in text.trimAscii.toString.splitOn "\n" do
    let [kind,label,event] := line.splitOn "\t" | none
    if kind == "fn" then
      guard (event.length == 64 && (names.isEmpty || index != 0))
      fnIndex := names.length
      names := label :: names
      index := 0
      continue
    guard (!names.isEmpty && label == toString index && index < 1000)
    let pc := 1000*fnIndex + index
    if kind == "let" then
      locals := locals.insert pc (event :: locals.getD pc [])
      continue
    guard (kind == "bb")
    index := index+1
    terms := terms.insert pc event
    for dest in ← successors event do
      edges := (pc,1000*fnIndex+dest) :: edges
    if let some name := callee event then
      if name == "guest" then effects := pc :: effects
      if let some calleeIndex := directory.idxOf? name then
        edges := (pc,1000*calleeIndex) :: edges
  guard (names.reverse == directory && terms.size == 1020)
  guard (edges.all fun edge => terms.contains edge.2)
  guard (effects == [17000])
  return ⟨⟨0,edges.reverse,effects⟩,terms,locals⟩

-- Read guard polarity from the exact discriminants. The output file
-- contains no proposed cut, witness, reachability verdict or graph.
def transfers (b : Blocks) : Bool :=
  let isTerm := fun pc s => b.terms[pc]? == some s
  let has := fun pc s => (b.locals.getD pc []).any (·.contains (s : String))
  let noProposal := "provider_proposal: const Option::<&target_provider_admission::TerminalTargetProviderProposal>::None"
  has 3027 noProposal && has 4022 noProposal &&
  isTerm 6 "switchInt(move _9) -> [0: bb12, otherwise: bb7];" &&
  isTerm 14001 "_9 = HostedTerminalProgram::<'_>::admit_runtime_supplies(move _10, move _11) -> [return: bb2, unwind: bb31];" &&
  isTerm 14002 "_8 = <std::result::Result<TerminalRuntimeSupplies, TerminalRuntimeError> as std::ops::Try>::branch(move _9) -> [return: bb3, unwind: bb31];" &&
  has 14003 "_13 = discriminant(_8);" &&
  isTerm 14003 "switchInt(move _13) -> [0: bb5, 1: bb6, otherwise: bb4];" &&
  has 14005 "_15 = move ((_8 as Continue).0:" && has 14005 "_16 = &_2;" &&
  isTerm 14005 "_5 = <TerminalRuntimeSupplies as PartialEq>::ne(move _6, move _16) -> [return: bb8, unwind: bb26];" &&
  isTerm 14008 "switchInt(move _5) -> [0: bb11, otherwise: bb9];" &&
  has 14014 "_25 = &_2;" && has 14017 "_34 = move _2;" &&
  isTerm 15158 "_217 = bind::<'_, TerminalInstance<'_, '_>>(move _1, move _218, move _219, move _221, move _223) -> [return: bb159, unwind: bb309];" &&
  isTerm 15159 "_216 = <std::result::Result<InstalledAdapters, TerminalRuntimeError> as std::ops::Try>::branch(move _217) -> [return: bb160, unwind: bb309];" &&
  isTerm 15160 "switchInt(move _224) -> [0: bb161, 1: bb162, otherwise: bb5];" &&
  isTerm 15190 "_280 = serial::Invocation::<'_, '_>::prepare(move _281, move _375, move _2, move _282) -> [return: bb203, unwind: bb308];" &&
  isTerm 15203 "_279 = <std::result::Result<serial::Invocation<'_, '_>, TerminalRuntimeError> as std::ops::Try>::branch(move _280) -> [return: bb204, unwind: bb308];" &&
  has 15204 "_283 = discriminant(_279);" &&
  isTerm 15204 "switchInt(move _283) -> [0: bb205, 1: bb206, otherwise: bb5];" &&
  has 15205 "_285 = move ((_279 as Continue).0:" && has 15205 "_278 = move _285;" &&
  has 15217 "_305 = &mut _278;" &&
  isTerm 15217 "_304 = serial::Invocation::<'_, '_>::invoke(move _305, move _306) -> [return: bb218, unwind: bb348];" &&
  isTerm 16010 "_13 = std::ptr::eq::<Psi>(move _14, move _16) -> [return: bb11, unwind: bb46];" &&
  isTerm 16011 "switchInt(move _13) -> [0: bb13, otherwise: bb12];" &&
  isTerm 16015 "_18 = <&[u8] as PartialEq>::ne(move _19, move _21) -> [return: bb16, unwind: bb46];" &&
  isTerm 16016 "switchInt(move _18) -> [0: bb19, otherwise: bb17];" &&
  isTerm 16019 "_27 = serial::Projection::capture(move _28, move _3, move _4) -> [return: bb20, unwind: bb46];" &&
  isTerm 16022 "switchInt(move _30) -> [0: bb23, 1: bb24, otherwise: bb5];" &&
  isTerm 16023 "_34 = serial::Projection::check(move _35) -> [return: bb26, unwind: bb43];" &&
  isTerm 16027 "switchInt(move _36) -> [0: bb28, 1: bb29, otherwise: bb5];" &&
  isTerm 16032 "_38 = serial::Projection::matches(move _39, move _40) -> [return: bb33, unwind: bb43];" &&
  isTerm 16033 "switchInt(move _38) -> [0: bb35, otherwise: bb34];" &&
  has 16034 "_44 = move _1;" && has 16036 "instance: move _44" &&
  has 16036 "_0 = std::result::Result::<serial::Invocation<'_, '_>, TerminalRuntimeError>::Ok(move _43);"

-- Search only proposes a path. CliFlow.follows rechecks the witness.
def witness (g : Graph) (dest : Nat) : Option (List Nat) := Id.run do
  let mut succs : Std.HashMap Nat (List Nat) := {}
  for (i,j) in g.edges do succs := succs.insert i (j :: succs.getD i [])
  let mut visited : Std.HashSet Nat := {}
  let mut work : List (Nat × List Nat) := [(g.entry,[])]
  for _ in [:g.edges.length+1] do
    let (n,chain) :: rest := work | break
    if n == dest then return some chain.reverse
    work := rest
    if !visited.contains n then
      visited := visited.insert n
      for m in succs.getD n [] do work := (m,m::chain) :: work
  return none

-- The ordinary command, the saved and direct arms of the extension
-- test, per-case runs, the common call, and each output path. The
-- caller continuation of an opaque worker call is overapproximated.
def entries := [0,7,12,2000,3000,3017,3028,3029,3030]
def checks : List Edge := [(16011,16012),(16016,16019),(16022,16023),
  (16027,16028),(16033,16034)]
def supply : Edge := (14008,14011)
def binding : Edge := (15160,15161)
def serial : Edge := (15204,15205)

def route (g : Graph) (entry : Nat) : Option Route := do
  let g := {g with entry}
  return ⟨g,cut g [supply],cut g [binding],cut g [serial],← witness g 17000,17000⟩

def constructorGraph (g : Graph) : Graph := {g with entry := 16000, effects := [16036]}

def verify (b : Blocks) : Bool :=
  let ctor := constructorGraph b.graph
  transfers b && (witness ctor 16036).any (follows ctor 16000 · 16036) &&
    checks.all (fun e => separates ctor (cut ctor [e])) &&
    entries.all (fun pc => (route b.graph pc).any CliFlow.check)

-- This is the only constructor of a reviewed set of routes used by
-- the executable checker. All entries and the constructor must pass.
def review (raw : ByteArray) (src : Inputs) : Option Blocks := do
  guard (stamp (compiled.1,raw) = compiled ∧ src.map stamp = files)
  let b ← parse (← String.fromUTF8? raw)
  guard (verify b)
  return b

variable {raw : ByteArray} {src : Inputs} {b : Blocks} {pc : Nat} {r : Route}

theorem verified (ok : review raw src = some b) :
    stamp (compiled.1,raw) = compiled ∧ src.map stamp = files ∧ verify b = true := by
  unfold review at ok
  cases a : String.fromUTF8? raw with
  | none => simp [a,guard,Option.bind,Bind.bind] at ok; split at ok <;> contradiction
  | some s =>
    by_cases h : stamp (compiled.1,raw) = compiled ∧ src.map stamp = files
    · cases data : parse s with
      | none => simp [h,a,data,guard] at ok
      | some g =>
        by_cases passed : verify g = true
        · simp [h,a,data,guard,passed] at ok
          exact ⟨h.1,h.2,ok ▸ passed⟩
        · simp [h,a,data,guard,passed] at ok; contradiction
    · simp [h,guard] at ok; contradiction

theorem checked (ok : review raw src = some b) (entry : pc ∈ entries) :
    ∃ r, route b.graph pc = some r ∧ CliFlow.check r = true := by
  have good := (verified ok).2.2
  have hit := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp good).2 pc entry
  cases found : route b.graph pc with
  | none => rw [found] at hit; contradiction
  | some r => exact ⟨r,rfl,by rw [found] at hit; exact hit⟩

theorem constructor (ok : review raw src = some b)
    {allow : Edge → Prop} (path : Path (constructorGraph b.graph) allow 16036)
    {e} (required : e ∈ checks) : allow e := by
  have good := (verified ok).2.2
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at good
  obtain ⟨found,mem,passed⟩ := dominates (good.1.2 e required) path (List.mem_singleton_self _)
  have same : found = e := List.mem_singleton.mp mem
  exact same ▸ passed

theorem ordinary {project pub lock pin} {t : CliPreflight.Ticket project pub lock pin}
    {inputs : CliInputs.Sources} (ok : review raw src = some b)
    (proof : CliSupplies.Checked t) (sources : CliInputs.check inputs = true)
    (entry : pc ∈ entries) (selected : route b.graph pc = some r)
    {f live env state} (path : Run r inputs.selector pub f live env state) :
    captured pub f = some (CliRust.expected t) ∧
    CliInvocation.receiver t (CliRust.expected t) = true ∧
    CliRust.admit t inputs (captured pub f) = true ∧
    state.stop ≠ some .badCode ∧ state.mode ≠ .internal ∧ state.mode ≠ .reentered := by
  obtain ⟨_,same,valid⟩ := checked ok entry
  cases Option.some.inj (same.symm.trans selected)
  exact deadlock_free proof valid sources path

#print axioms verified
#print axioms checked
#print axioms constructor
#print axioms ordinary
end Omega.Synchronization.Compiler.CliMir
