import PsiSiteWire

namespace Omega.Synchronization.Compiler.SiteWire
open Hosted Hosted.Link Serial Mandatory

variable {kind : CallGraph.Profile} {pub : ByteArray} {ms other : List Control.Description}

theorem exact : check kind pub ms = true ↔
    ∃ stop, (read kind).run ⟨pub,0,pub.size,0⟩ = .ok (ms,stop) := by
  unfold check decode?
  cases (read kind).run ⟨pub,0,pub.size,0⟩ with
  | error _ => simp
  | ok result => cases result; simp

-- The provider roster is read before any machine. An image with the
-- same machine bodies but a different selection, owner, target or
-- refinement cannot inherit a successful comparison.
theorem providers (ok : check kind pub ms = true) :
    ∃ r exits rows next,
      (providerSection kind).run ⟨pub,0,pub.size,0⟩ =
        .ok ((r,exits,rows),next) ∧
      providers? kind pub = some r ∧ providerPolicy kind exits r := by
  obtain ⟨stop,success⟩ := exact.mp ok
  unfold providers?
  unfold read machineSection at success
  cases h : (providerSection kind).run ⟨pub,0,pub.size,0⟩ with
  | error e => simp only [StateT.run_bind, h] at success; contradiction
  | ok pair =>
    obtain ⟨⟨inventory,exits,expected⟩,next⟩ := pair
    by_cases yes : providerPolicy kind exits inventory
    · exact ⟨inventory,exits,expected,next,rfl,rfl,yes⟩
    · simp only [StateT.run_bind, h] at success
      simp [Bind.bind, Except.bind, ExitWire.need, yes] at success
      contradiction

theorem changed_provider {p : ServiceWire.Profile}
    (mismatch : ∀ r, providers? (some p) pub = some r → ¬providerPolicy (some p) false r) :
    check (some p) pub ms = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨r,exits,_,_,_,agree,valid⟩ := providers ok
  apply mismatch r agree
  cases p <;> exact valid

theorem unique (ok : check kind pub ms = true) (next : check kind pub other = true) :
    ms = other :=
  Option.some.inj ((of_decide_eq_true ok).symm.trans (of_decide_eq_true next))

theorem refused (bad : decode? kind pub = none) : check kind pub ms = false := by
  simp [check,bad]

-- Look up by the actual machine ID and block ID, then by position in the
-- serialized block. Operation IDs need not increase in block order.
def lookup (raw : List Control.Description) (pc : Cursor.PC) : Option Control.Site := do
  let m ← raw.find? (·.id == pc.machine)
  let b ← m.blocks.find? (·.id == pc.block)
  b.sites[pc.index]?

def instruction (k : CallGraph.Profile) (bytes : ByteArray) (pc : Cursor.PC) :=
  (decode? k bytes).bind (fun raw => lookup raw pc)

theorem moved (ok : check kind pub ms = true) {pc : Cursor.PC}
    (diff : lookup ms pc ≠ lookup other pc) : check kind pub other = false := by
  apply Bool.eq_false_iff.mpr
  intro next
  exact diff (congrArg (fun code => lookup code pc) (unique ok next))

-- Linking can resolve a boundary but cannot select another machine,
-- block, operation position or continuation. Includes dormant sites.
theorem fetch (ok : check kind pub ms = true) (table : Bindings) (pc : Cursor.PC) :
    Cursor.fetch (Control.link table ms) pc =
      (instruction kind pub pc).map (Control.action table) := by
  have same : decode? kind pub = some ms := of_decide_eq_true ok
  simp [Cursor.fetch, Control.link, instruction, same, lookup, List.find?_map,
    Option.bind_map, Option.map_bind, Function.comp_def]

def Matches (k : CallGraph.Profile) (bytes : ByteArray)
    (bindings : Bindings) (code : Cursor.Code) (vm : List Vm.Lowered) (pc : Cursor.PC) : Prop :=
  ∃ site op, instruction k bytes pc = some op ∧
    Vm.selectSite code vm pc = some site ∧ vm[site.owner]? = some site.fast ∧
    Vm.accepted code pc site = true ∧ Vm.fetch code pc site = some (Control.action bindings op)

-- Check the saved return stack as well as the currently scheduled PC.
theorem frames {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {vm : List Vm.Lowered} {env : Environment} {state : Cursor.Config}
    (ok : check kind pub ms = true)
    (path : Vm.ManifestReach c env (Control.link table ms) vm state) :
    ∀ pc ∈ state.pc :: state.saved, Matches kind pub table (Control.link table ms) vm pc := by
  obtain ⟨indexed,cursor⟩ := Vm.manifest_iff.mp path
  obtain ⟨admit,valid,_⟩ := Cursor.run_refines cursor
  intro pc member
  have ready : Cursor.ready (Control.link table ms) pc = true := by
    rcases List.mem_cons.mp member with rfl | saved
    · exact valid.1
    · exact valid.2.1 _ saved
  obtain ⟨slot,selected,held,checked,eq⟩ := Vm.manifest_available admit indexed ready
  unfold Cursor.ready at ready
  rw [fetch ok table] at ready eq
  cases h : instruction kind pub pc with
  | none => simp [h] at ready
  | some op => exact ⟨slot,op,h,selected,held,checked,by simpa [h] using eq⟩

-- A retained manifest witnesses one possible translation. The VM may
-- also validate a different translation on each lazy cache miss. At
-- every current or saved PC, every accepted choice must implement the
-- action from the installed bytes. A refusal cannot advance the VM.
theorem lazy_runs {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {vm : List Vm.Lowered} (env : Environment)
    (ok : Control.check c ms vm = true) (bodies : check kind q.bytes ms = true) :
    let code := Control.link table ms
    Vm.Reach c env code (Cursor.initial code c.val.entry) ∧
    (∀ s, Vm.Reach c env code s ↔ Vm.ManifestReach c env code vm s) ∧
    ∀ s, Vm.Reach c env code s →
      (∀ pc ∈ s.pc :: s.saved, ∃ op,
        instruction kind c.val.bytes pc = some op ∧
        (∃ site, Vm.accepted code pc site = true) ∧
        (∀ site, Vm.accepted code pc site = true →
          Vm.fetch code pc site = some (Control.action table op)) ∧
        (∀ slot, Control.action table op ≠ .unbound slot)) ∧
      (∀ site u t, Vm.step code site u s = some t ↔
        Vm.accepted code s.pc site = true ∧ Cursor.step code u s = t) ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  let code := Control.link table ms
  have equiv (s) : Vm.Reach c env code s ↔ Vm.ManifestReach c env code vm s := by
    rw [Vm.run_iff, Vm.manifest_iff]
    exact ⟨fun path => ⟨((Bool.and_eq_true _ _).mp ok).2,path⟩, And.right⟩
  refine ⟨(equiv _).mpr (Control.start ok), equiv, ?_⟩
  intro s run
  have cursor := Vm.run_refines run
  have admit := (Cursor.run_refines cursor).1
  obtain ⟨_,same,_,_,safe⟩ := Vm.run_safe run
  refine ⟨?_,fun _ _ _ => Vm.step_exact admit,safe⟩
  intro pc member
  rw [same] at bodies
  obtain ⟨site,op,read,_,_,accepted,_⟩ := frames bodies ((equiv s).mp run) pc member
  have found : Cursor.fetch code pc = some (Control.action table op) := by
    rw [fetch bodies, read]
    rfl
  refine ⟨op,read,⟨site,accepted⟩,fun _ valid => (Vm.fetch_exact admit valid).trans found,?_⟩
  intro slot bad
  exact Cursor.unbound_unreachable cursor member slot (found.trans (congrArg some bad))

-- The two launches may use independent provider and live-set witnesses.
-- A certificate also supplies a start, ruling out vacuous safety.
theorem paired {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {left right : Bindings} {first second : Option Installation} {active live : Nat → Bool}
    {d : CertifiedPsi q bs offers catalog left first active}
    {s : CertifiedPsi q bs offers catalog right second live}
    {vm : List Vm.Lowered} {a b : ByteArray} {id : Manifest.Identity}
    (env : Environment) (ok : Control.check d ms vm = true)
    (same : matchesInstallation d.val s.val = true)
    (roster : Cohort.checkRoster q.bytes [d.val,s.val] = true)
    (records : Cohort.check q.bytes [⟨d.val.bytes,a⟩, ⟨s.val.bytes,b⟩] = some id)
    (calls : CallGraph.check kind q.bytes ms = true)
    (bodies : check kind q.bytes ms = true) :
    let x := Control.link left ms
    let y := Control.link right ms
    check kind d.val.bytes ms = true ∧ check kind s.val.bytes ms = true ∧
    (∀ k, left.lookup k = right.lookup k) ∧ x = y ∧
    Vm.ManifestReach d env x vm (Cursor.initial x d.val.entry) ∧
    Vm.ManifestReach s env y vm (Cursor.initial y s.val.entry) ∧
    (∀ state, Vm.ManifestReach d env x vm state ↔ Vm.ManifestReach s env y vm state) ∧
    ∀ state, Vm.ManifestReach d env x vm state ∨ Vm.ManifestReach s env y vm state →
      (∀ pc ∈ state.pc :: state.saved,
        Matches kind d.val.bytes left x vm pc ∧ Matches kind s.val.bytes right y vm pc) ∧
      state.stop ≠ some .badCode ∧ state.mode ≠ .internal ∧ state.mode ≠ .reentered := by
  obtain ⟨_,_,direct,saved,_,_,_,code,firstStart,secondStart,_⟩ :=
    Cohort.paired env ok same roster records
  obtain ⟨_,_,_,_,slots,equiv,safe⟩ :=
    CallGraph.paired env ok same roster records calls
  have aok : check kind d.val.bytes ms = true := by rw [direct]; exact bodies
  have bok : check kind s.val.bytes ms = true := by rw [saved]; exact bodies
  refine ⟨aok,bok,slots,code,firstStart,secondStart,equiv,?_⟩
  intro state path
  have aRun := path.elim (fun r => r) (equiv state).mpr
  have bRun := (equiv state).mp aRun
  exact ⟨fun pc mem => ⟨frames aok aRun pc mem, frames bok bRun pc mem⟩,safe state path⟩

#print axioms exact
#print axioms providers
#print axioms changed_provider
#print axioms unique
#print axioms refused
#print axioms moved
#print axioms fetch
#print axioms frames
#print axioms lazy_runs
#print axioms paired

end Omega.Synchronization.Compiler.SiteWire
