import PsiControl

namespace Omega.Synchronization.Compiler.ExitLinks
open Hosted Hosted.Link Serial Cursor

-- One actual boundary and its public requirement per completion. Preserve
-- the order of machines, blocks and sites, including repeated dormant uses.
abbrev Links := List (Nat × Nat)

def ids (ms : List Control.Description) : List Nat :=
  (ms.flatMap fun m => m.blocks.flatMap Control.BlockData.sites).filterMap fun
    | .slot id true => some id
    | _ => none

private def allowed (table : Bindings) (id req : Nat) : Bool :=
  decide (id ≠ 0 ∧ req ≠ 0) &&
    match table.lookup (Control.slotKey id true) with
    | none => false
    | some (fact, target) =>
      valid (Control.slotKey id true) fact target &&
        decide ((fact = 3 ∧ target ≠ 0 ∧ id = req) ∨ (fact = 5 ∧ target = 0))

-- The host primitive may implement a public requirement with a different
-- boundary ID. No executable site for that public ID is required.
def checkIds (ordered : List Nat) (table : Bindings) (published installed : Links) : Bool :=
  decide (published = installed ∧ installed.map Prod.fst = ordered) &&
    installed.all fun (id, req) => decide (installed.lookup id = some req) && allowed table id req

def check (ms : List Control.Description) (table : Bindings) (published installed : Links) : Bool :=
  checkIds (ids ms) table published installed

def Route (table : Bindings) (id req : Nat) : Prop :=
  id ≠ 0 ∧ req ≠ 0 ∧
    ((id = req ∧ ∃ t, t ≠ 0 ∧ table.lookup (Control.slotKey id true) = some (3,t) ∧
        Control.resolvedAction table id true = .bound t true) ∨
     (table.lookup (Control.slotKey id true) = some (5,0) ∧
        Control.resolvedAction table id true = .row (38,5)))

variable {ms : List Control.Description} {table : Bindings} {published installed : Links}
  {id req : Nat}

private theorem route (ok : allowed table id req = true) : Route table id req := by
  obtain ⟨nz, ok⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨a, b⟩ := of_decide_eq_true nz
  refine ⟨a,b,?_⟩
  split at ok
  · contradiction
  next fact target hit =>
    obtain ⟨valid, form⟩ := Bool.and_eq_true _ _ |>.mp ok
    rcases of_decide_eq_true form with ⟨rfl, ne, rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨rfl, target, ne, hit, by simp [Control.resolvedAction, hit, valid, ne]⟩
    · exact .inr ⟨hit, by simp [Control.resolvedAction, hit, valid]⟩

theorem exact_links (ok : check ms table published installed = true) :
    published = installed ∧ installed.map Prod.fst = ids ms ∧
    ∀ id req, (id,req) ∈ installed → installed.lookup id = some req ∧ Route table id req := by
  simp only [check, checkIds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1.1, ok.1.2, ?_⟩
  intro id req mem
  have h := ok.2 (id,req) mem
  exact ⟨h.1, route h.2⟩

theorem functional (ok : check ms table published installed = true)
    {other : Nat} (a : (id,req) ∈ installed) (b : (id,other) ∈ installed) : req = other :=
  Option.some.inj (((exact_links ok).2.2 _ _ a).1.symm.trans ((exact_links ok).2.2 _ _ b).1)

theorem site (ok : check ms table published installed = true)
    {m : Control.Description} {b : Control.BlockData} (owner : m ∈ ms)
    (block : b ∈ m.blocks) (atSite : Control.Site.slot id true ∈ b.sites) :
    ∃ r, (id,r) ∈ installed ∧ Route table id r ∧
      ∀ other, (id,other) ∈ installed → other = r := by
  have occurs : id ∈ ids ms := List.mem_filterMap.mpr
    ⟨.slot id true, List.mem_flatMap.mpr ⟨m,owner,List.mem_flatMap.mpr ⟨b,block,atSite⟩⟩, rfl⟩
  rw [← (exact_links ok).2.1] at occurs
  obtain ⟨⟨_,r⟩, mem, rfl⟩ := List.mem_map.mp occurs
  exact ⟨r, mem, ((exact_links ok).2.2 _ _ mem).2, fun _ h => functional ok h mem⟩

-- Even if both executions would dispatch the identical row (38,5),
-- changing just the hidden public requirement cannot pass replay.
theorem changed_host (ok : check ms table published installed = true)
    (mem : (id,req) ∈ installed) (host : table.lookup (Control.slotKey id true) = some (5,0))
    {candidate : Links} {other : Nat} (changed : (id,other) ∈ candidate) (ne : other ≠ req) :
    Control.resolvedAction table id true = .row (38,5) ∧
    check ms table published candidate = false := by
  obtain ⟨same, _, all⟩ := exact_links ok
  rcases (all id req mem).2.2.2 with ⟨_,_,_,hit,_⟩ | external
  · simp [host] at hit
  refine ⟨external.2, Bool.eq_false_iff.mpr ?_⟩
  intro replay
  rw [← (exact_links replay).1, same] at changed
  exact ne (functional ok changed mem)

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {capture : Option Installation} {live : Nat → Bool}
  {c : Mandatory.CertifiedPsi q bs offers catalog table capture live} {vm : List Vm.Lowered}

-- Numeric link identity complements the mandatory image and VM checks.
-- Authentic extraction and actual external adapter semantics remain host
-- obligations. No runtime trace or reachability filter supplies the links.
theorem all_runs (env : Environment) (verified : Control.check c ms vm = true)
    (ok : check ms table published installed = true) :
    let code := Control.link table ms
    Control.issue c ms vm = some ⟨c,verified⟩ ∧
    Mandatory.launch q bs offers catalog table capture live = some c.val ∧
    published = installed ∧ installed.map Prod.fst = ids ms ∧
    (∀ id req, (id,req) ∈ installed → installed.lookup id = some req ∧ Route table id req) ∧
    Vm.ManifestReach c env code vm (initial code c.val.entry) ∧
    (∀ s, Vm.ManifestReach c env code vm s ↔ Cursor.Reach c env code s) ∧
    ∀ s, Vm.ManifestReach c env code vm s →
      capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
      ms.map Control.inventory = bs ∧ c.val.bodies = ms.map (Hosted.Link.bind table ∘ Control.inventory) ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨same, order, all⟩ := exact_links ok
  obtain ⟨launch, start, equivalent, _⟩ := Control.all_runs env ⟨c,verified⟩
  exact ⟨by simp [Control.issue, verified], launch, same, order, all, start, equivalent,
    fun _ path => Control.replay_safe verified path⟩

-- The second mandatory installation need only agree on installed bodies.
-- Its bytes, entry and catalog already match by independent admission.
-- This applies to both the report-slot and full-control order checks.
theorem paired_ids {ordered : List Nat} {right : Bindings} {second : Option Installation}
    {other : Nat → Bool} (direct : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (saved : Mandatory.CertifiedPsi q bs offers catalog right second other)
    (bodies : direct.val.bodies = saved.val.bodies)
    (ok : checkIds ordered table published installed = true) :
    (∀ again, checkIds ordered right published again = true ↔ again = installed) ∧
    ∀ i id : Nat, ordered[i]? = some id → ∃ req, installed[i]? = some (id,req) ∧
      Route table id req ∧
      table.lookup (Control.slotKey id true) = right.lookup (Control.slotKey id true) ∧
      Control.resolvedAction table id true = Control.resolvedAction right id true := by
  have firstReplay := (Mandatory.launch_iff.mp direct.property).2.2
  have nextReplay := (Mandatory.launch_iff.mp saved.property).2.2
  have d := firstReplay
  have s := nextReplay
  simp only [Gate.replay, certified, Bool.and_eq_true, decide_eq_true_eq] at d s
  obtain ⟨da,db,_⟩ := Hosted.Link.exact_link d.2.2
  obtain ⟨sa,sb,_⟩ := Hosted.Link.exact_link s.2.2
  have same : matchesInstallation direct.val saved.val = true :=
    decide_eq_true ⟨da.symm.trans sa, db.symm.trans sb, d.1.symm.trans s.1, bodies⟩
  have slots := (Hosted.Link.paired firstReplay nextReplay same).2
  have allowedEq : allowed table = allowed right := by
    funext id req
    simp only [allowed, slots]
  have first := ok
  simp only [checkIds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at first
  constructor
  · intro again
    constructor
    · intro accepted
      simp only [checkIds, Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact accepted.1.1.symm.trans first.1.1
    · rintro rfl
      simpa only [checkIds, allowedEq] using ok
  · intro i id found
    rw [← first.1.2, List.getElem?_map] at found
    obtain ⟨⟨_,req⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨req, hit, route (first.2 _ (List.mem_of_getElem? hit)).2, slots _,
      by simp only [Control.resolvedAction, slots]⟩

private def sample : List Control.Description :=
  [⟨1,1,false,[⟨1,[.slot 1 true]⟩]⟩,
   ⟨2,1,false,[⟨1,[.slot 2 true]⟩,⟨2,[.slot 7 false,.slot 2 true]⟩]⟩]
private def bindings : Bindings := [(3,3,2),(5,5,0)]
private def links : Links := [(1,1),(2,1),(2,1)]

example : check sample bindings links links = true := by decide
example : check sample bindings links [(1,1),(2,1),(2,2)] = false := by decide
example : check sample bindings links [(1,1),(2,1)] = false := by decide
example : let xs := [(2,1),(1,1),(2,1)]; check sample bindings xs xs = false := by decide
example : let xs := [(1,1),(2,1),(2,2)]; check sample bindings xs xs = false := by decide
example : let xs := [(1,2),(2,1),(2,1)]; check sample bindings xs xs = false := by decide
example : let xs := [(1,1),(2,8),(2,8)]; check sample bindings xs xs = true := by decide
example : let xs := [(1,1),(2,2),(2,2)]; check sample bindings xs xs = true := by decide
example : check sample [(3,3,0),(5,5,0)] links links = false := by decide
example : check sample [(3,3,2),(5,5,2)] links links = false := by decide
example : check sample [(3,3,2)] links links = false := by decide
example : let xs := [(1,1),(2,0),(2,0)]; check sample bindings xs xs = false := by decide

#print axioms exact_links
#print axioms functional
#print axioms site
#print axioms changed_host
#print axioms all_runs
#print axioms paired_ids

end Omega.Synchronization.Compiler.ExitLinks
