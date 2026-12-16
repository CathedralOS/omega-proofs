import PsiCliSlots

namespace Omega.Synchronization.Compiler.CliBinding
open Hosted Hosted.Link Serial Mandatory
open CliPlan (Binding Site)

-- Bind a review to the root, full immutable input, candidate roster,
-- descriptor order, complete dispatch and PC inventory of one product.
-- The reviewer must derive these independently from the publication and
-- target ABI. Never use the observed dispatch as the approval.
structure Product where
  image : ByteArray
  root : Nat
  code : List Control.Description
  candidates : Offers
  descriptors : List Nat
  table : Bindings
  methods : List Binding

-- Preserve the completion bit. A completion for the same numeric boundary
-- cannot stand in for a call and a local provider is not a host service.
def completion : CliPlan.Leaf → Bool
  | .processExit => true
  | .syscall _ => false

def project (b : Binding) : Nat × Nat × Nat :=
  (Control.slotKey b.id (completion b.leaf), b.leaf.fact, 0)

def external (table : Bindings) : Bindings :=
  table.filter fun (_,fact,_) => ![2,3,12,253].contains fact

abbrev Occurrence := Cursor.PC × Nat

-- Enumerate by instruction position, including repeated slots and dormant
-- bodies. Local, unbound and sealed actions remain subject to the complete
-- mandatory link, liveness, provider and VM checks.
def uses (table : Bindings) (code : List Control.Description) : List Occurrence :=
  let slots := (external table).map Prod.fst
  code.flatMap fun m => m.blocks.flatMap fun b =>
    b.sites.zipIdx.filterMap fun (op,n) =>
      match op with
      | .slot id exit =>
        let key := Control.slotKey id exit
        if slots.contains key then some (⟨m.id,b.id,n⟩,key) else none
      | _ => none

structure Call where
  pc : Cursor.PC
  site : Site

def Call.position (call : Call) : Occurrence :=
  (call.pc, Control.slotKey call.site.binding.id call.site.exit)

-- A host method table comes from the installed adapters. The serial fact
-- alone cannot distinguish two descriptors or two local Linux adapters.
-- Bind every call occurrence and enforce descriptor and flock restrictions.
def dispatch (src : CliBuild.Inputs) (target : String) (code : List Control.Description)
    (table : Bindings) (expected actual : List Binding) (calls : List Call) : Bool :=
  decide (external table = expected.map project) &&
  decide (uses table code = calls.map Call.position) &&
  CliPlan.check src target CliServices.catalog expected actual (calls.map Call.site)

variable {src : CliBuild.Inputs} {target : String} {expected actual : List Binding}
  {calls : List Call} {table : Bindings} {ms : List Control.Description}

theorem covered (ok : dispatch src target ms table expected actual calls = true) :
    src = CliBuild.expected ∧ target = "linux_x86_64" ∧ actual = expected ∧
    external table = actual.map project ∧ uses table ms = calls.map Call.position ∧
    (actual.map Binding.id).Nodup ∧
    ∀ x ∈ calls, x.site.binding ∈ actual ∧ x.site.tag = 38 ∧
      x.site.fact = x.site.binding.leaf.fact ∧
      x.site.stream = CliPlan.streamFd x.site.binding.leaf ∧
      (x.site.exit = true ↔ x.site.binding.leaf = .processExit) := by
  simp only [dispatch, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨s,t,_,same,ids,_,_,every⟩ := CliPlan.exact ok.2
  exact ⟨s,t,same,by rw [same]; exact ok.1.1,ok.1.2,ids,
    fun _ h => every _ (List.mem_map_of_mem h)⟩

theorem no_wait (ok : dispatch src target ms table expected actual calls = true)
    {pos} (present : pos ∈ uses table ms) :
    ∃ x ∈ calls, x.position = pos ∧
      (x.site.binding.leaf = .syscall CliServices.flock →
        ∃ flags, x.site.flags = some flags ∧ ∀ holders fd,
          CliServices.lockResult holders fd flags ≠ .waiting) := by
  rw [(covered ok).2.2.2.2.1] at present
  obtain ⟨x,h,eq⟩ := List.mem_map.mp present
  exact ⟨x,h,eq,fun lock => CliPlan.lock_flags ((Bool.and_eq_true _ _).mp ok).2
    (List.mem_map_of_mem h) lock⟩

-- No external call, even in an unreachable block, may be omitted by
-- supplying a shorter manifest. Resolve the concrete PC, not just the ID.
theorem at_pc (ok : dispatch src target ms table expected actual calls = true)
    {pc : Cursor.PC} {id : Nat} {exit : Bool}
    (fetch : SiteWire.lookup ms pc = some (.slot id exit))
    (host : Control.slotKey id exit ∈ (external table).map Prod.fst) :
    ∃ x ∈ calls, x.pc = pc ∧ x.site.binding.id = id ∧ x.site.exit = exit ∧
      x.site.binding ∈ actual ∧ x.site.fact = x.site.binding.leaf.fact ∧
      x.site.stream = CliPlan.streamFd x.site.binding.leaf ∧
      (x.site.binding.leaf = .syscall CliServices.flock →
        ∃ flags, x.site.flags = some flags ∧ ∀ holders fd,
          CliServices.lockResult holders fd flags ≠ .waiting) := by
  unfold SiteWire.lookup at fetch
  obtain ⟨m,hm,tail⟩ := Option.bind_eq_some_iff.mp fetch
  obtain ⟨b,hb,hsite⟩ := Option.bind_eq_some_iff.mp tail
  have machine : m.id = pc.machine := by simpa using (List.find?_some hm)
  have block : b.id = pc.block := by simpa using (List.find?_some hb)
  have occurrence : (pc,Control.slotKey id exit) ∈ uses table ms := by
    apply List.mem_flatMap.mpr
    refine ⟨m,List.mem_of_find?_eq_some hm,List.mem_flatMap.mpr
      ⟨b,List.mem_of_find?_eq_some hb,List.mem_filterMap.mpr
        ⟨(.slot id exit,pc.index),List.mem_zipIdx_iff_getElem?.mpr hsite,?_⟩⟩⟩
    simp [machine,block,host]
  obtain ⟨x,mem,same,flags⟩ := no_wait ok occurrence
  obtain ⟨hit,_,fact,fd,_⟩ := (covered ok).2.2.2.2.2.2 x mem
  simp only [Call.position,Prod.mk.injEq,Control.slotKey] at same
  refine ⟨x,mem,same.1,?_,?_,hit,fact,fd,flags⟩
  all_goals
    have e := same.2
    cases h : x.site.exit <;> cases exit <;> simp [h] at e ⊢ <;> omega

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {capture : Option Installation} {live : Nat → Bool}
  {c : CertifiedPsi q bs offers catalog table capture live}
  {vm : List Vm.Lowered} {p : Product} {record : ByteArray}

def check (product : Product) (source : CliBuild.Inputs) (platform : String)
    (installed : List Binding) (evidence : List Call) (identity : ByteArray)
    (cert : CertifiedPsi q bs offers catalog table capture live)
    (code : List Control.Description) (lowered : List Vm.Lowered) : Bool :=
  decide (q.bytes = product.image ∧ q.entry = product.root ∧ code = product.code ∧
    offers = product.candidates ∧ catalog = product.descriptors ∧ table = product.table) &&
  Cohort.checkRoster q.bytes [cert.val] &&
  (Cohort.check q.bytes [⟨cert.val.bytes,identity⟩]).isSome &&
  Control.check cert code lowered &&
  dispatch source platform code table product.methods installed evidence

theorem exact (ok : check p src target actual calls record c ms vm = true) :
    q.bytes = p.image ∧ c.val.bytes = p.image ∧ c.val.entry = p.root ∧
    ms = p.code ∧ offers = p.candidates ∧ c.val.descriptors = p.descriptors ∧
    table = p.table ∧ actual = p.methods ∧ record.size = 66 ∧
    Manifest.read? p.image = some (⟨c.val.bytes,record⟩ : Cohort.Retained).identity ∧
    Control.check c ms vm = true ∧ dispatch src target ms table p.methods actual calls = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨pub,root,code,cand,desc,tab⟩,_⟩,id,identity⟩,control⟩,plan⟩ := ok
  obtain ⟨read,_,every⟩ := Cohort.checked.mp identity
  obtain ⟨same,size,key⟩ := every ⟨c.val.bytes,record⟩ (by simp)
  obtain ⟨_,_,_,entry,roster,_⟩ := Mandatory.deadlock_free c.property
    (⟨fun _ => False, by simp⟩)
  refine ⟨pub,same.trans pub,entry.symm.trans root,code,cand,roster.symm.trans desc,tab,
    (covered plan).2.2.1,size,?_,control,plan⟩
  rw [← pub]
  exact read.trans (congrArg some key)

theorem all_runs (ok : check p src target actual calls record c ms vm = true)
    (env : Environment) :
    let code := Control.link p.table p.code
    Vm.Reach c env code (Cursor.initial code p.root) ∧
    ∀ s, Vm.Reach c env code s →
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨_,_,root,code,_,_,tab,_,_,_,control,_⟩ := exact ok
  rw [← tab, ← code, ← root]
  exact ⟨Vm.run_iff.mpr (Vm.manifest_iff.mp (Control.start control)).2,
    fun _ path => (Vm.run_safe path).2.2.2.2⟩

#print axioms covered
#print axioms no_wait
#print axioms at_pc
#print axioms exact
#print axioms all_runs
end Omega.Synchronization.Compiler.CliBinding
