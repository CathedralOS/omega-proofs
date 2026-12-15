import PsiServiceBuild
import PsiEntryNames
import PsiServiceWire
import PsiExitOrigin

namespace Omega.Synchronization.Compiler.ServiceAdmission
open Hosted Hosted.Link Serial Cursor ServiceWire

-- Decide solely from the literal service selection. There is no fallback
-- to a smaller profile when a byte or installation check fails.
def profile (b : ServiceBuild.Plan) : Profile :=
  if b.services == ["ProcessExit"] then .exit else .console

def providers (p : Profile) : Offers :=
  (List.range' 1 p.publicExit).map fun k => (k,k+1)

def names (p : Profile) : List (Nat × String) :=
  (providers p).map fun (k,t) =>
    (t, if k == p.publicExit then "NativeProcessExit::exit_process"
        else "LinuxX86Console::" ++ methods[k-1]?.getD "")

-- Keys contain the completion bit. In the reviewed installation the two
-- descriptor operations are host calls. Slice calls must remain unbound.
-- The mandatory checker separately refuses reachable unbound actions.
def policy (p : Profile) : Bindings :=
  let localRows := (providers p).map fun (k,t) =>
    if k == p.publicExit then (Control.slotKey k true, 3, t)
    else (Control.slotKey k false, 2, t)
  localRows ++ [(Control.slotKey (p.publicExit+1) true, 5, 0)] ++
    if p == .console then [(20,4,0),(22,4,0),(24,253,0),(26,253,0)] else []

structure Evidence where
  plan : ServiceBuild.Plan
  directory : EntryNames.Names
  wire : Reading

def Evidence.kind (e : Evidence) := profile e.plan

def Evidence.exits (e : Evidence) : ExitWire.Declarations :=
  let k := e.kind.publicExit
  ⟨e.wire.entry,k,k+1,k,e.wire.requirementPos⟩

def keys (ms : List Control.Description) := sites (ms.map Control.inventory)

def Agrees (q : Request) (ms : List Control.Description) (e : Evidence) : Prop :=
  e.plan.services.Perm e.kind.services ∧ e.plan.entry = "entry_start" ∧
  q.entry = 1 ∧ e.wire.entry = q.entry ∧ e.directory.entry = q.entry ∧
  e.directory.names.lookup q.entry = some e.plan.entry ∧
  e.directory.names.map Prod.fst = ms.map Control.Description.id ∧
  (e.directory.names.drop 1).take e.kind.publicExit = names e.kind ∧
  e.wire.flags = ms.map Control.Description.declaration ∧
  e.wire.candidates = (providers e.kind).map (fun (k,t) => (ms.length+k,t)) ∧
  (∀ k ∈ keys ms, ((policy e.kind).lookup k).isSome = true)

instance (q ms e) : Decidable (Agrees q ms e) := by unfold Agrees; infer_instance

-- Preflight is independent of installation. The caller cannot choose
-- offsets, service IDs, provider machines or a different profile.
def translation (build : ByteArray) (q : Request) (ms : List Control.Description) :
    Option Evidence := do
  let b ← ServiceBuild.extract build
  let d ← EntryNames.decode? q.bytes
  let r ← ServiceWire.decode? (profile b) q.bytes
  let e : Evidence := ⟨b,d,r⟩
  if Agrees q ms e then some e else none

def Published (build : ByteArray) (q : Request) (ms : List Control.Description)
    (e : Evidence) : Prop :=
  ServiceBuild.extract build = some e.plan ∧ ServiceBuild.Allowed e.plan ∧
  CallSource.serviceTokens build = some (ServiceBuild.render e.plan) ∧
  EntryNames.decode? q.bytes = some e.directory ∧
  (∀ x, (q.entry,x) ∈ e.directory.names ↔ x = e.plan.entry) ∧
  ServiceWire.decode? e.kind q.bytes = some e.wire ∧ Fits e.kind e.wire ∧ Agrees q ms e

variable {build : ByteArray} {q : Request} {ms : List Control.Description} {e : Evidence}
  {offers : Offers} {table : Bindings} {published installed : ExitLinks.Links}

theorem publishes (ok : translation build q ms = some e) : Published build q ms e := by
  obtain ⟨b,src,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,dir,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,wire,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  next agree =>
    cases rest
    obtain ⟨allowed,tokens⟩ := ServiceBuild.extract_exact src
    refine ⟨src,allowed,tokens,dir,?_,wire,(ServiceWire.exact wire).2,agree⟩
    intro x
    rw [← EntryNames.lookup_iff dir, agree.2.2.2.2.2.1]
    exact ⟨fun eq => (Option.some.inj eq).symm, fun eq => congrArg some eq.symm⟩
  · contradiction

def Installed (q : Request) (offers : Offers) (table : Bindings)
    (ms : List Control.Description) (published installed : ExitLinks.Links)
    (e : Evidence) : Prop :=
  offers = providers e.kind ∧ (table.map Prod.fst).Nodup ∧
  (∀ row ∈ table, row.1 ∈ keys ms ∧ (policy e.kind).lookup row.1 = some row.2) ∧
  (∀ k ∈ keys ms, table.lookup k = (policy e.kind).lookup k) ∧
  ExitLinks.check ms table published installed = true ∧
  ExitOrigin.Matches q table ms installed e.exits (e.kind.publicExit+1) ∧
  (e.kind = .exit → ExitOrigin.covers q offers table ms published installed = true)

instance (q offers table ms published installed e) :
    Decidable (Installed q offers table ms published installed e) := by
  unfold Installed
  infer_instance

def check (build : ByteArray) (q : Request) (offers : Offers) (table : Bindings)
    (ms : List Control.Description) (published installed : ExitLinks.Links) : Bool :=
  match translation build q ms with
  | none => false
  | some e => decide (Installed q offers table ms published installed e)

def Covered (build : ByteArray) (q : Request) (offers : Offers) (table : Bindings)
    (ms : List Control.Description) (published installed : ExitLinks.Links) : Prop :=
  ∃ e, Published build q ms e ∧ Installed q offers table ms published installed e ∧
    published = installed ∧
    ∀ k ∈ keys ms, ∃ v, table.lookup k = some v ∧ (policy e.kind).lookup k = some v

theorem coverage (ok : check build q offers table ms published installed = true) :
    Covered build q offers table ms published installed := by
  unfold check at ok
  split at ok
  · contradiction
  next e read =>
    have issued := publishes read
    have bound := of_decide_eq_true ok
    have ⟨_,_,_,sitesOk,links,_,_⟩ := bound
    refine ⟨e,issued,bound,(ExitLinks.exact_links links).1,?_⟩
    have ⟨_,_,_,_,_,_,_,agree⟩ := issued
    have ⟨_,_,_,_,_,_,_,_,_,_,known⟩ := agree
    intro k hk
    obtain ⟨v, hit⟩ := Option.isSome_iff_exists.mp (known k hk)
    exact ⟨v,(sitesOk k hk).trans hit,hit⟩

-- The selected service plan fixes every installed action, including
-- dormant sites. Changing both provider reports cannot change this fact.
theorem unique {other : Bindings} {pub inst : ExitLinks.Links}
    (a : check build q offers table ms published installed = true)
    (b : check build q offers other ms pub inst = true)
    {k} (hk : k ∈ keys ms) : table.lookup k = other.lookup k := by
  unfold check at a b
  cases read : translation build q ms with
  | none => simp [read] at a
  | some e =>
    rw [read] at a b
    exact ((of_decide_eq_true a).2.2.2.1 k hk).trans ((of_decide_eq_true b).2.2.2.1 k hk).symm

-- The provider list in the report is the declaration-level candidate
-- list in the semantic section after shifting past the local machines.
theorem candidates (ok : check build q offers table ms published installed = true) :
    ∃ e, Published build q ms e ∧
      e.wire.candidates = offers.map (fun (k,t) => (ms.length+k,t)) ∧
      e.wire.flags = ms.map Control.Description.declaration := by
  obtain ⟨e,issued,bound,_,_⟩ := coverage ok
  have ⟨_,_,_,_,_,_,_,agree⟩ := issued
  have ⟨_,_,_,_,_,_,_,_,flags,physical,_⟩ := agree
  exact ⟨e,issued,by rw [bound.1]; exact physical,flags⟩

-- Check the finite policy inside Lean, separately from checking an image.
-- In particular no ordinary site can refer to an exit or vice versa.
private theorem declared (p : Profile) :
    ∀ row ∈ policy p, row.1 / 2 ∈ List.range' 1 p.roles.length ∧
      valid row.1 row.2.1 row.2.2 = true ∧
      (row.1 % 2 = 1 ↔ row.1 / 2 = p.publicExit ∨ row.1 / 2 = p.publicExit+1) := by
  cases p <;> decide

-- Start from an actual instruction, without assuming that it has been
-- reported as an effect, is reachable, or appears in the active closure.
theorem site (ok : check build q offers table ms published installed = true)
    {m : Control.Description} {b : Control.BlockData} {id : Nat} {exit : Bool}
    (machine : m ∈ ms) (block : b ∈ m.blocks) (slot : Control.Site.slot id exit ∈ b.sites) :
    ∃ e, Published build q ms e ∧ id ∈ e.wire.references ∧
      (exit = true ↔ id = e.kind.publicExit ∨ id = e.kind.publicExit+1) ∧
      Control.action table (.slot id exit) = Control.action (policy e.kind) (.slot id exit) ∧
      Control.action table (.slot id exit) ≠ .opaque := by
  have key : Control.slotKey id exit ∈ keys ms := by
    refine List.mem_flatMap.mpr ⟨Control.inventory m,List.mem_map_of_mem machine,?_⟩
    refine List.mem_filterMap.mpr ⟨(38,Control.slotKey id exit),?_,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨.slot id exit,
      List.mem_flatMap.mpr ⟨b,block,slot⟩, rfl⟩)
  obtain ⟨e,issued,_,_,known⟩ := coverage ok
  obtain ⟨⟨fact,target⟩,hit,expected⟩ := known _ key
  obtain ⟨left,right,rows,_⟩ := List.lookup_eq_some_iff.mp expected
  have mem : (Control.slotKey id exit,fact,target) ∈ policy e.kind := by
    simp [rows]
  have ⟨ref,allowed,kind⟩ := declared e.kind _ mem
  have div : Control.slotKey id exit / 2 = id := by cases exit <;> simp [Control.slotKey] <;> omega
  have bit : Control.slotKey id exit % 2 = 1 ↔ exit = true := by
    cases exit <;> simp [Control.slotKey, Nat.add_mod]
  change valid (Control.slotKey id exit) fact target = true at allowed
  change Control.slotKey id exit / 2 ∈ _ at ref
  simp only [div, bit] at ref kind
  have ⟨_,_,_,_,_,_,fits,_⟩ := issued
  refine ⟨e,issued,by rw [fits.1]; exact ref,kind,?_,?_⟩
  · simp only [Control.action, Control.resolvedAction, hit, expected]
  · simp [Control.action, Control.resolvedAction, hit, allowed]
    split <;> first | simp | split <;> simp

variable {bs : List Body} {catalog : List Nat} {capture : Option Installation}
  {live : Nat → Bool} {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {vm : List Vm.Lowered}

theorem all_runs (env : Environment) (control : Control.check c ms vm = true)
    (ok : check build q offers table ms published installed = true) :
    let code := Control.link table ms
    Mandatory.launch q bs offers catalog table capture live = some c.val ∧
    Vm.ManifestReach c env code vm (initial code c.val.entry) ∧
    (∀ s, Vm.ManifestReach c env code vm s ↔ Cursor.Reach c env code s) ∧
    ∀ s, Vm.ManifestReach c env code vm s →
      capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
      Covered build ⟨c.val.bytes,c.val.entry⟩ offers table ms published installed ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨launch, start, equiv, _⟩ := Control.all_runs env (ms := ms) (vm := vm) ⟨c,control⟩
  refine ⟨launch,start,equiv,?_⟩
  intro s run
  obtain ⟨cap,bytes,entry,_,_,safe⟩ := Control.replay_safe control run
  exact ⟨cap,bytes,entry,by rw [← bytes, ← entry]; exact coverage ok,safe⟩

#print axioms publishes
#print axioms coverage
#print axioms candidates
#print axioms unique
#print axioms site
#print axioms all_runs

end Omega.Synchronization.Compiler.ServiceAdmission
