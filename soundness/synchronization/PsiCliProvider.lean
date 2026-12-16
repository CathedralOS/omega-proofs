import PsiCliWire
import PsiSiteExecution
import PsiArgumentSerial

namespace Omega.Synchronization.Compiler.CliProvider
open CliWire (Kind)
open Hosted Hosted.Link Serial Mandatory

-- Policy comes from the reviewing host. The table key is 2 * boundary
-- plus the completion bit. A dormant unbound slot must stay unbound.
def policy : Kind → Bindings
  | .arguments => [(2,2,3),(4,253,0),(6,253,0),(8,253,0),(10,253,0),
      (12,11,0),(14,11,0),(16,253,0),(18,11,0)]
  | .stderr => [(2,2,2),(10,4,0),(12,253,0)]

def inactive : Kind → List Nat
  | .arguments => [2,4] -- Linux ARM and Darwin
  | .stderr => [3,4,5] -- write, write_byte and write_stderr_bytes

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
  decide (Matches k target q offers table live) && CliWire.check k b q.bytes ms &&
  Cohort.checkRoster q.bytes [p] && (Cohort.check q.bytes [⟨p.bytes,record⟩]).isSome

variable {k : Kind} {b : ServiceBuild.Project} {target : String} {q : Request}
    {bs : List Body} {offers : Offers} {catalog : List Nat} {table : Bindings}
    {live : Nat → Bool} {capture : Option Installation}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {p : Installation} {ms : List Control.Description} {vm : List Vm.Lowered}
    {record : ByteArray}

theorem exact (ok : check k b target q offers table live p ms record = true) :
    Matches k target q offers table live ∧
    (∃ r, CliWire.decode? k q.bytes = some r ∧ CliWire.Fits k b ms r) ∧
    Cohort.checkRoster q.bytes [p] = true ∧ p.bytes = q.bytes ∧ record.size = 66 ∧
    Manifest.read? q.bytes = some (⟨p.bytes,record⟩ : Cohort.Retained).identity := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨matchesPolicy,wire⟩,roster⟩,id,records⟩ := ok
  obtain ⟨r,_,_,read,fit⟩ := CliWire.exact wire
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
  | .arguments => [(1,.bound 3 false),(6,.row (38,11)),(7,.row (38,11)),(9,.row (38,11))]
  | .stderr => [(1,.bound 2 false),(5,.row (38,4))]

-- Connect the two possible host dispatch classes to their different
-- contracts. Stderr may stay outside indefinitely. The private cursor
-- includes contention-free serial reacquisition after allocation.
theorem host_call (env : Environment) {id fact : Nat}
    (allowed : (id, Cursor.Action.row (38,fact)) ∈ actions k) :
    (k = .arguments ∧ id ∈ [6,7,9] ∧ fact = 11 ∧
      ∀ s i, ArgumentCursor.Private s i → ∀ rejected,
        Serial.targets env (Serial.decode (38,fact)) (ArgumentCursor.outcome s i rejected)) ∨
    (k = .stderr ∧ id = 5 ∧ fact = 4 ∧
      ∀ result, Serial.targets env (Serial.decode (38,fact)) result →
        result = .running ∨ result = .outside ∨ result = .finished) := by
  cases k with
  | arguments =>
    simp [actions] at allowed
    obtain ⟨mem,rfl⟩ : (id ∈ [6,7,9]) ∧ fact = 11 := by simp; grind
    exact .inl ⟨rfl,mem,rfl,fun _ _ alone => ArgumentCursor.dispatch env alone⟩
  | stderr =>
    simp [actions] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    exact .inr ⟨rfl,rfl,rfl,env.contract⟩

private theorem known (kind : Kind) :
    ∀ r ∈ policy kind, r.2.1 = 253 ∨
      (r.1 % 2 = 0 ∧ (r.1 / 2, Control.action (policy kind) (.slot (r.1 / 2) false)) ∈ actions kind) := by
  cases kind <;> decide

private theorem classify {id : Nat} {exit : Bool}
    (supported : Control.action (policy k) (.slot id exit) ≠ .opaque)
    (active : Control.action (policy k) (.slot id exit) ≠ .unbound id) :
    exit = false ∧ (id, Control.action (policy k) (.slot id exit)) ∈ actions k := by
  generalize found : (policy k).lookup (Control.slotKey id exit) = row
  cases row with
  | none => simp [Control.action,Control.resolvedAction,found] at supported
  | some pair =>
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have mem : (Control.slotKey id exit,pair) ∈ policy k := by rw [eq]; simp
    rcases known k _ mem with dormant | ⟨even,action⟩
    · obtain ⟨fact,machine⟩ := pair
      change fact = 253 at dormant
      subst fact
      simp only [Control.action,Control.resolvedAction,found] at supported active
      split at supported
      · contradiction
      next validRow =>
        have yes : valid (Control.slotKey id exit) 253 machine = true := by simpa using validRow
        have zero : machine = 0 := by
          unfold valid at yes
          split at yes <;> simp_all
        subst machine
        simp [yes] at active
    · cases exit <;> simp [Control.slotKey] at even action ⊢
      exact action

def instruction (k : Kind) (bytes : ByteArray) (pc : Cursor.PC) : Option Control.Site := do
  let raw ← CliWire.decode? k bytes
  SiteWire.lookup raw.code pc

private theorem fetch (ok : check k b target q offers table live p ms record = true) (pc : Cursor.PC) :
    Cursor.fetch (Control.link table ms) pc =
      (instruction k p.bytes pc).map (Control.action (policy k)) := by
  obtain ⟨⟨_,_,_,grants,_⟩,⟨_,read,_,_,_,_,_,_,_,_,code⟩,_,same,_⟩ := exact ok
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
  let code := Control.link table ms
  refine ⟨Vm.run_iff.mpr (Vm.manifest_iff.mp (Control.start control)).2, ?_⟩
  intro s path
  obtain ⟨_,_,_,_,proper,safe,noReentry⟩ := Vm.run_safe path
  refine ⟨proper,safe,noReentry,?_⟩
  intro pc member
  have cursor := Vm.run_refines path
  obtain ⟨admit,valid,run⟩ := Cursor.run_refines cursor
  have exec := Mandatory.run_refines run
  have graph := Hosted.refines policy_reviewed (execution_admitted exec).2.2
  have callable := (stack_refines policy_reviewed exec).1 _ (List.mem_map_of_mem (f := Cursor.PC.machine) member)
  have active := Serial.included graph callable
  have ready : Cursor.ready code pc = true := by
    rcases List.mem_cons.mp member with rfl | saved
    · exact valid.1
    · exact valid.2.1 _ saved
  obtain ⟨site,_,_,accepted,_⟩ := Vm.manifest_available admit ((Bool.and_eq_true _ _).mp control).2 ready
  obtain ⟨actual,found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨op,read,eq⟩ := Option.map_eq_some_iff.mp ((fetch ok pc).symm.trans found)
  subst actual
  refine ⟨?_,op,read,⟨site,accepted⟩,fun _ validSite => (Vm.fetch_exact admit validSite).trans found,?_⟩
  · intro bad
    rw [(exact ok).1.2.2.2.2 pc.machine bad] at active
    contradiction
  · rintro id exit rfl
    apply classify
    · intro bad
      rw [bad] at found
      exact Bool.noConfusion (admit.symm.trans (Cursor.opaque_refused found))
    · intro bad
      exact Cursor.unbound_unreachable cursor member id (found.trans (congrArg some bad))

#print axioms exact
#print axioms refused
#print axioms host_call
#print axioms all_runs

end Omega.Synchronization.Compiler.CliProvider
