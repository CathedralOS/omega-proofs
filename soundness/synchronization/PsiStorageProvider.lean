import PsiStorageWire
import PsiProviderSafety
import PsiPageLedger

namespace Omega.Synchronization.Compiler.StorageProvider
open StorageWire (Kind)
open Hosted Hosted.Link Serial Mandatory

-- Policy comes from the reviewing host. The table key is 2 * boundary
-- plus the completion bit. A dormant unbound slot must stay unbound.
def policy : Kind → Bindings
  | .metadata => (14*2,2,15) ::
      ((List.range' 50 77).filter (fun id => ![64,74,84,85].contains id)).map fun id =>
        (id*2, match id with
          | 51 => (2,52)
          | 60 => (2,61)
          | 88 => (2,89)
          | 125 => (4,0)
          | _ => (253,0))
  | .buffer => [(2,2,5),(6,2,7),(8,2,14),(10,12,0),(12,12,0),(14,12,0),(16,12,0),
      (18,253,0),(20,253,0),(22,253,0),(24,253,0),(26,253,0),(28,253,0),(30,11,0),(32,11,0)]

def inactive (k : Kind) : List Nat :=
  let selected := match k with
    | .metadata => [15,52,61,89]
    | .buffer => [5,7,14]
  (k.offers.map Prod.snd).filter (fun id => !selected.contains id)

-- A candidate is not an installation. Compare the selected action of
-- every slot, including dormant grants, independently of the live set.
def Matches (k : Kind) (target : String) (q : Request) (offers : Offers)
    (table : Bindings) (live : Nat → Bool) : Prop :=
  target = "linux_x86_64" ∧ q.entry = 1 ∧ offers = k.offers ∧ table = policy k ∧
  ∀ id ∈ inactive k, live id = false

instance (k target q offers table live) : Decidable (Matches k target q offers table live) := by
  unfold Matches; infer_instance

def check (k : Kind) (b : ServiceBuild.Project) (target : String) (q : Request)
    (offers : Offers) (table : Bindings) (live : Nat → Bool) (p : Installation)
    (ms : List Control.Description) (record : ByteArray) : Bool :=
  decide (Matches k target q offers table live) && StorageWire.check k b q.bytes ms &&
  Cohort.checkRoster q.bytes [p] && (Cohort.check q.bytes [⟨p.bytes,record⟩]).isSome

variable {k : Kind} {b : ServiceBuild.Project} {target : String} {q : Request}
    {bs : List Body} {offers : Offers} {catalog : List Nat} {table : Bindings}
    {live : Nat → Bool} {capture : Option Installation}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {p : Installation} {ms : List Control.Description} {vm : List Vm.Lowered}
    {record : ByteArray}

theorem exact (ok : check k b target q offers table live p ms record = true) :
    Matches k target q offers table live ∧
    (∃ r, StorageWire.decode? k q.bytes = some r ∧ StorageWire.Fits k b ms r) ∧
    Cohort.checkRoster q.bytes [p] = true ∧ p.bytes = q.bytes ∧ record.size = 66 ∧
    Manifest.read? q.bytes = some (⟨p.bytes,record⟩ : Cohort.Retained).identity := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨matchesPolicy,wire⟩,roster⟩,id,records⟩ := ok
  obtain ⟨r,_,_,read,fit⟩ := StorageWire.exact wire
  obtain ⟨found,_,all⟩ := Cohort.checked.mp records
  obtain ⟨same,size,key⟩ := all ⟨p.bytes,record⟩ (by simp)
  exact ⟨matchesPolicy,⟨r,read,fit⟩,roster,same,size,found.trans (congrArg some key)⟩

theorem refused (diff : target ≠ "linux_x86_64" ∨ q.entry ≠ 1 ∨
    offers ≠ k.offers ∨ table ≠ policy k ∨ p.bytes ≠ q.bytes) :
    check k b target q offers table live p ms record = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨⟨t,e,o,a,_⟩,_,_,bytes,_⟩ := exact ok
  simp [t,e,o,a,bytes] at diff

-- Check the very ticket issued by the ordinary mandatory replay. This
-- additional decision only returns evidence about its supplied snapshot.
def review (k : Kind) (b : ServiceBuild.Project) (target : String) (record : ByteArray)
    (ticket : { x : CertifiedPsi q bs offers catalog table capture live //
      Control.check x ms vm = true }) :
    Option { x : CertifiedPsi q bs offers catalog table capture live //
      Control.check x ms vm = true ∧ check k b target q offers table live x.val ms record = true } :=
  if h : check k b target q offers table live ticket.val.val ms record = true
  then some ⟨ticket.val,ticket.property,h⟩ else none

-- Slot identity survives lowering even when several methods share a
-- synchronization class. These are the only reachable boundary actions.
def actions : Kind → List (Nat × Cursor.Action)
  | .metadata => [(14,.bound 15 false),(51,.bound 52 false),(60,.bound 61 false),
      (88,.bound 89 false),(125,.row (38,4))]
  | .buffer => [(1,.bound 5 false),(3,.bound 7 false),(4,.bound 14 false),
      (5,.row (38,12)),(6,.row (38,12)),(7,.row (38,12)),(8,.row (38,12)),
      (15,.row (38,11)),(16,.row (38,11))]

-- A metadata query can wait outside the program. The ledger covers both
-- host page calls and local byte access through the installed resolver.
theorem host_call (env : Environment) {id fact : Nat}
    (allowed : (id, Cursor.Action.row (38,fact)) ∈ actions k) :
    (k = .metadata ∧ id = 125 ∧ fact = 4 ∧
      ∀ result, Serial.targets env (Serial.decode (38,fact)) result →
        result = .running ∨ result = .outside ∨ result = .finished) ∨
    (k = .buffer ∧ ((id ∈ [5,6,7,8] ∧ fact = 12) ∨ (id ∈ [15,16] ∧ fact = 11)) ∧
      ∀ (ops : List PageLedger.Call) (s : Workers.State 1),
        Workers.Reaches (fun _ => PageLedger.program ops) s → ∀ rejected,
        Serial.targets env (Serial.decode (38,fact)) (PageLedger.outcome s rejected)) := by
  cases k with
  | metadata =>
    simp [actions] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    exact .inl ⟨rfl,rfl,rfl,env.contract⟩
  | buffer =>
    simp [actions] at allowed
    have slot : (id ∈ [5,6,7,8] ∧ fact = 12) ∨ (id ∈ [15,16] ∧ fact = 11) := by
      simp; grind
    refine .inr ⟨rfl,slot,?_⟩
    intro ops s runs rejected
    rcases slot with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact PageLedger.dispatch env runs rejected

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem known (kind : Kind) :
    ProviderSafety.Classified (policy kind) (actions kind) := by
  cases kind <;> decide

def instruction (k : Kind) (bytes : ByteArray) (pc : Cursor.PC) : Option Control.Site := do
  let raw ← StorageWire.decode? k bytes
  SiteWire.lookup raw.code pc

private theorem fetch (ok : check k b target q offers table live p ms record = true) (pc : Cursor.PC) :
    Cursor.fetch (Control.link table ms) pc =
      (instruction k p.bytes pc).map (Control.action (policy k)) := by
  obtain ⟨⟨_,_,_,grants,_⟩,⟨_,read,_,_,_,_,_,_,_,code⟩,_,same,_⟩ := exact ok
  simp [Cursor.fetch, Control.link, instruction, same, read, code, grants, SiteWire.lookup,
    List.find?_map, Option.bind_map, Option.map_bind, Function.comp_def]

-- No trace premise. The retained VM lowering supplies one possible site.
-- The implementation may choose any accepted lowering on a later miss.
theorem all_runs (env : Environment) (control : Control.check c ms vm = true)
    (ok : check k b target q offers table live c.val ms record = true) :
    let code := Control.link table ms
    Vm.Reach c env code (Cursor.initial code c.val.entry) ∧
    ∀ s, Vm.Reach c env code s →
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered ∧
      ∀ pc ∈ s.pc :: s.saved, pc.machine ∉ inactive k ∧
        ∃ op, instruction k c.val.bytes pc = some op ∧
          (∃ site, Vm.accepted code pc site = true) ∧
          (∀ site, Vm.accepted code pc site = true →
            Vm.fetch code pc site = some (Control.action (policy k) op)) ∧
          (∀ id exit, op = .slot id exit →
            exit = false ∧ (id,Control.action (policy k) op) ∈ actions k) := by
  exact ProviderSafety.all_runs env control (known k) (exact ok).1.2.2.2.2 (fetch ok)

#print axioms exact
#print axioms refused
#print axioms host_call
#print axioms all_runs

end Omega.Synchronization.Compiler.StorageProvider
