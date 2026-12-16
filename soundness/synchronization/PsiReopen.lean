import PsiSelfPublication

namespace Omega.Synchronization.Compiler.Reopen
open LocalPsi SelfFetch SelfBytes

-- The shared scanner also serves the record evaluator. The local
-- publication wrapper and both ordinary interpreters pass zero sites.
def matchesCount (limit : Nat) (complete slots : Bool) (rows : List Nat)
    (expected : Nat) : Bool :=
  match tally limit rows 0 0 with
  | some (n,k) => complete && n > 0 && k == expected && slots == (expected != 0)
  | none => false

theorem zero_iff {limit complete slots rows} :
    matchesCount limit complete slots rows 0 = true ↔
      Mandatory.selfHost complete slots rows = true ∧ rows.length ≤ limit := by
  rw [← scan_iff]
  unfold matchesCount scanOK
  cases tally limit rows 0 0 with
  | none => simp
  | some result =>
    obtain ⟨n,k⟩ := result
    cases k <;> cases slots <;> simp

private theorem zero_scan {limit complete slots rows} :
    matchesCount limit complete slots rows 0 = scanOK limit complete slots rows := by
  rw [Bool.eq_iff_iff, zero_iff, scan_iff]

-- A source artifact may still require an installation. Only the ready
-- constructor represents closed_local. The other constructor carries
-- the received load account and the checked preparation flag.
inductive Custody where
  | ready (image : Local)
  | received (image : Local) (prepOK : Bool)

def inventory (services requirements : Nat) : List Nat :=
  services :: requirements :: List.replicate 9 0

def reopen (r : Reader) (q : Request) (output : Bytes)
    (written services requirements : Nat) : Option Custody := do
  guard (0 < written ∧ written ≤ output.length)
  let bytes := output.take written
  let c ← r.decode bytes
  let reject := refuses q bytes.length c
  guard (!(reject .format || reject .bounds || reject .root))
  guard (c.identity = q.expected ∧ c.declarations.toList = inventory services requirements)
  let image := Local.mk bytes c
  if services ≠ 0 ∨ requirements ≠ 0 then return .received image false
  guard (matchesCount limit64 c.finished c.slots c.rows 0)
  return .ready image

-- The two possible results of charging a load account both leave
-- unprepared code ineligible. Neither host nor contained admission may
-- manufacture a successful preparation from a pending declaration.
def prepare (charged : Bool) : Custody → Option Local
  | .ready p => some p
  | .received p prepOK => if charged && prepOK then some p else none

variable {r : Reader} {q : Request} {output : Bytes}
  {written services requirements : Nat} {p : Local}

theorem pending {flag} (h : reopen r q output written services requirements =
    some (.received p flag)) :
    flag = false ∧
    (services ≠ 0 ∨ requirements ≠ 0) ∧
    p.bytes = output.take written ∧ r.decode p.bytes = some p.catalog ∧
    p.catalog.identity = q.expected ∧
    p.catalog.declarations.toList = inventory services requirements ∧
    ∀ charged, prepare charged (.received p flag) = none := by
  unfold reopen at h
  simp only [bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨_, _, c, dec, _, _, _, checked, result⟩ := h
  simp [guard, failure] at checked
  split at result
  · rename_i req
    cases result
    exact ⟨rfl,req,rfl,dec,checked.1,checked.2,fun charged => by simp [prepare]⟩
  · simp [Option.bind_eq_some_iff] at result

private theorem zeros (c : Catalog) :
    c.declarations.toList = inventory 0 0 ↔ c.declarations.toList.all (· == 0) = true := by
  change c.declarations.toList = List.replicate 11 0 ↔ _
  rw [List.eq_replicate_iff, List.all_eq_true]
  simp

-- This is equivalence on the original byte slice and decoded catalog.
-- Even a dormant row or a failed scan still fails local publication.
theorem ready_iff :
    reopen r q output written services requirements = some (.ready p) ↔
    services = 0 ∧ requirements = 0 ∧ publish r q output written = some p := by
  unfold reopen publish publishWith
  by_cases h : services ≠ 0 ∨ requirements ≠ 0
  · simp [h, Option.bind_eq_some_iff]
    omega
  have : services = 0 ∧ requirements = 0 := by omega
  obtain ⟨rfl,rfl⟩ := this
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  simp [Option.bind_eq_some_iff, guard, failure, tests, refuses, zero_scan, zeros, and_assoc]

theorem executable_iff {charged} :
    (reopen r q output written services requirements).bind (prepare charged) = some p ↔
    services = 0 ∧ requirements = 0 ∧ Valid r q output written p := by
  rw [← publication_iff, ← ready_iff]
  constructor
  · intro h
    obtain ⟨image, read, ok⟩ := Option.bind_eq_some_iff.mp h
    cases image with
    | ready a => cases ok; exact read
    | received a flag =>
      simp [(pending read).1, prepare] at ok
  · intro h
    rw [h]
    rfl

theorem no_blocked_group {charged} (ok :
    (reopen r q output written services requirements).bind (prepare charged) = some p)
    (blocked : Nat → Prop) : ¬ Compatibility.BlockWitness p.catalog.rows blocked :=
  LocalPsi.no_blocked_group (publication_iff.mpr (executable_iff.mp ok).2.2) blocked

-- The interpreter tests the request branch before its ordinary allowlist.
-- Model a possible request even if later argument checks would refuse it.
inductive Action where
  | localStep (site : Site)
  | request (site : Site)
  deriving DecidableEq

def select (image : Image) (pc : PC) (requestCount : Nat) : Option Action := do
  let s ← fetch image pc
  guard (pc.offset < s.stop && s.stop ≤ image.limit pc.owner)
  if pc.left ≠ 0 ∧ s.tag = 35 ∧ requestCount ≠ 0 then return .request s
  guard (accepts image.machines (pc.left == 0) s)
  return .localStep s

-- Recover the empty request table from publication and the independent
-- launch-time count check. No premise fixes the requestCount argument.
theorem local_count {charged requestCount}
    (ok : (reopen r q output written services requirements).bind (prepare charged) = some p)
    (check : matchesCount limit64 p.catalog.finished p.catalog.slots p.catalog.rows requestCount = true) :
    requestCount = 0 := by
  have slots := (Mandatory.neutral_iff.mp (executable_iff.mp ok).2.2.gate).2.1
  unfold matchesCount at check
  split at check
  · simp [slots] at check
    exact check.2
  · contradiction

-- Pointwise equality includes refusal, terminators and unindexed positions.
theorem selection {charged requestCount}
    (ok : (reopen r q output written services requirements).bind (prepare charged) = some p)
    (check : matchesCount limit64 p.catalog.finished p.catalog.slots p.catalog.rows requestCount = true)
    (pc : PC) :
    select (p.machine r) pc requestCount = (dispatch (p.machine r) pc).map Action.localStep := by
  rw [local_count ok check]
  cases h : fetch (p.machine r) pc with
  | none => simp [select, dispatch, h]
  | some s =>
    by_cases range : pc.offset < s.stop ∧ s.stop ≤ (p.machine r).limit pc.owner
    · cases a : accepts (p.machine r).machines (pc.left == 0) s <;>
        simp [select, dispatch, h, guard, range.1, range.2, a, failure]
    · simp [select, dispatch, h, guard, range, failure]

theorem every_step {charged requestCount pc rest action}
    (ok : (reopen r q output written services requirements).bind (prepare charged) = some p)
    (check : matchesCount limit64 p.catalog.finished p.catalog.slots p.catalog.rows requestCount = true)
    (path : Reach (p.machine r) (pc :: rest))
    (step : select (p.machine r) pc requestCount = some action) :
    ∃ site, action = .localStep site ∧ p.bytes = output.take written ∧
      maySync (pc.left == 0) site = false ∧
      (calls (pc.left == 0) site = true → ∃ m ∈ p.catalog.roster, site.callee = some m) ∧
      ∃ offset tag, pc.offset ≤ offset ∧ offset < site.stop ∧
        p.semantic[offset]? = some tag ∧ tag.toNat = site.tag ∧ site.stop ≤ p.catalog.length := by
  rw [selection ok check] at step
  obtain ⟨site,h,rfl⟩ := Option.map_eq_some_iff.mp step
  exact ⟨site,rfl,all_dispatches (publication_iff.mpr (executable_iff.mp ok).2.2) path h⟩

-- A boundary operation is only a possible handoff with a nonempty
-- request table. The local selector rejects it before any advancement.
private def callSite : Site := ⟨35,false,none,1⟩
private def frame : PC := ⟨1,1,0,1⟩
private def boundary : Image :=
  ⟨[1],true,true,[35],fun _ _ => some (0,1),fun _ _ => some callSite,fun _ => 1⟩

example : select boundary frame 1 = some (.request callSite) := by decide
example : select boundary frame 0 = none := by decide

-- The restricted source policy is an ordered list. Unknown branches,
-- changed outcomes and extra code all fail recognition. The extractor
-- checks the surrounding decoder, constructors and the nine zero counts.
private def refusal (expr : String) := expr ++ " -> ReopenedPublication::Refused,"

def clauses : List String :=
  [refusal Test.format.expression, refusal Test.bounds.expression, refusal Test.root.expression,
   refusal "!|closed|::psi_identity_eq(@identity, expected) || !uninstalled_declarations(@summary.counts)",
   refusal "summary.counts.service_count != services || summary.counts.boundary_machine_count != requirements",
   "// The checked wire image still needs a provider. It cannot",
   "// satisfy local execution or preparation without installation.",
   "services != 0 || requirements != 0 -> {",
   "let scope: |closed|::InvocationCodeScope = |closed|::InvocationCodeScope { has_scope: false, owner_token: 0 };",
   "let work: |closed|::LoadAccount = |closed|::LoadAccount { limit: summary.work.limit, used: summary.work.used };",
   "ReopenedPublication::Checked {",
   "module: |closed|::closed_received(identity, scope, start, len, work, false)",
   "}", "},", refusal Test.scan.expression]

def interpret (lines : List String) (r : Reader) (q : Request) (output : Bytes)
    (written services requirements : Nat) (charged : Bool) : Option Local := do
  guard (lines = clauses)
  let custody ← reopen r q output written services requirements
  prepare charged custody

theorem interpreted {lines charged} :
    interpret lines r q output written services requirements charged = some p ↔
      lines = clauses ∧ services = 0 ∧ requirements = 0 ∧ Valid r q output written p := by
  rw [← executable_iff (charged := charged)]
  by_cases h : lines = clauses <;> simp [interpret, guard, h, failure]

-- Exercise both branches with a nonempty declaration. An already
-- prepared received module is distinct from the unprepared result here.
private def ident : Identity := ⟨143,Vector.replicate 32 0⟩
private def request : Request := ⟨ident,1,1⟩
private def catalog : Catalog :=
  ⟨4,true,0,1,ident,1,Vector.replicate 11 0,0,0,true,false,[],[(1,[0])],fun _ => 1⟩
private def reader (c : Catalog) : Reader :=
  ⟨fun _ => some c, ⟨fun _ _ => none,fun _ _ _ _ => none,fun _ _ _ _ => none⟩,
    ⟨fun _ _ _ => none, fun _ _ _ _ => none⟩⟩
private def imported := {catalog with
  declarations := (Vector.replicate 11 0).set 0 1
  slots := true
  globals := [152]}

example : reopen (reader catalog) request [13] 1 0 0 = some (.ready ⟨[13],catalog⟩) := rfl
example : reopen (reader imported) request [13] 1 1 0 =
    some (.received ⟨[13],imported⟩ false) := rfl
example : reopen (reader imported) request [13] 1 0 0 = none := rfl
example : reopen (reader imported) request [13] 1 0 1 = none := rfl
example : reopen (reader {catalog with globals := [152]}) request [13] 1 0 0 = none := rfl
example : prepare true (.received ⟨[13],imported⟩ true) = some ⟨[13],imported⟩ := rfl

#print axioms zero_iff
#print axioms interpreted
#print axioms pending
#print axioms ready_iff
#print axioms executable_iff
#print axioms no_blocked_group
#print axioms local_count
#print axioms selection
#print axioms every_step
end Omega.Synchronization.Compiler.Reopen
