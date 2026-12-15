import PsiExitLinks
import PsiExitBytes

namespace Omega.Synchronization.Compiler.ExitOrigin
open Hosted Hosted.Link Serial Cursor ExitWire

-- The independent little-endian encoding binds the public ID to the
-- primitive's physical requirement field, including all high bytes.
def le64 (id : Nat) : ByteArray :=
  ⟨((List.range 8).map fun k => UInt8.ofNat (id / (256 ^ k))).toArray⟩

def field (bytes : ByteArray) (d : Declarations) : ByteArray :=
  bytes.extract d.requirementPos (d.requirementPos + 8)

def expected (ms : List Control.Description) (d : Declarations) : ExitLinks.Links :=
  (ExitLinks.ids ms).map fun id => (id, d.publicId)

-- The provider must enter at the host exit. Membership elsewhere in its
-- machine or an unrelated valid provider cannot satisfy this condition.
def Matches (q : Request) (table : Bindings) (ms : List Control.Description)
    (links : ExitLinks.Links) (d : Declarations) (t : Nat) : Prop :=
  d.entry = q.entry ∧ d.publicId ≠ 0 ∧ d.publicId < d.primitive ∧
  d.requirement = d.publicId ∧ field q.bytes d = le64 d.publicId ∧
  d.publicId ∈ ExitLinks.ids ms ∧ d.primitive ∈ ExitLinks.ids ms ∧
  (∀ id ∈ ExitLinks.ids ms, id = d.publicId ∨ id = d.primitive) ∧
  links = expected ms d ∧
  t ≠ 0 ∧ table.lookup (Control.slotKey d.publicId true) = some (3,t) ∧
  table.lookup (Control.slotKey d.primitive true) = some (5,0) ∧
  Control.resolvedAction table d.publicId true = .bound t true ∧
  Control.resolvedAction table d.primitive true = .row (38,5) ∧
  fetch (Control.link table ms) (enter (Control.link table ms) t) = some (.row (38,5))

instance (q table ms links d t) : Decidable (Matches q table ms links d t) := by
  unfold Matches
  infer_instance

def check (q : Request) (table : Bindings) (ms : List Control.Description)
    (published installed : ExitLinks.Links) : Bool :=
  ExitLinks.check ms table published installed &&
    match ExitWire.decode? q.bytes with
    | none => false
    | some d =>
      match table.lookup (Control.slotKey d.publicId true) with
      | none => false
      | some (_, t) => decide (Matches q table ms installed d t)

variable {q : Request} {table : Bindings} {ms : List Control.Description}
  {published installed : ExitLinks.Links} {d : Declarations} {t : Nat}

theorem origin (ok : check q table ms published installed = true) :
    published = installed ∧ ∃ d t, ExitWire.decode? q.bytes = some d ∧
      Matches q table ms installed d t := by
  obtain ⟨links, raw⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨(ExitLinks.exact_links links).1, ?_⟩
  split at raw
  · contradiction
  next d read =>
    split at raw
    · contradiction
    next _ t _ => exact ⟨d,t,read,of_decide_eq_true raw⟩

-- Agreement between arbitrarily many edited reports cannot change a
-- single requirement when the image and typed exit positions stay fixed.
theorem unique {other : Bindings} {p' i' : ExitLinks.Links}
    (a : check q table ms published installed = true)
    (b : check q other ms p' i' = true) :
    published = p' ∧ installed = i' := by
  obtain ⟨ha,d,t,read,h⟩ := origin a
  obtain ⟨hb,d',t',read',h'⟩ := origin b
  have same := Option.some.inj (read.symm.trans read')
  subst d'
  obtain ⟨_,_,_,_,_,_,_,_,left,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,right,_⟩ := h'
  exact ⟨ha.trans ((left.trans right.symm).trans hb.symm), left.trans right.symm⟩

theorem transfer (h : Matches q table ms installed d t) (s : Config) (u v : Choice)
    (running : s.mode = .running) (active : s.stop = none)
    (first : u.sponsored = true) (second : v.sponsored = true)
    (ok : u.failed = false) (ok' : v.failed = false)
    (site : fetch (Control.link table ms) s.pc =
      some (Control.resolvedAction table d.publicId true)) :
    let code := Control.link table ms
    let called := step code u s
    called = {s with pc := enter code t} ∧ step code v called = {called with mode := .finished} := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,action,_,dest⟩ := h
  rw [action] at site
  simp [step, active, running, first, second, ok, ok', site, Cursor.dispatch, dest]
  rfl

variable {bs : List Body} {offers : Offers} {catalog : List Nat}
  {capture : Option Installation} {live : Nat → Bool}
  {c : Mandatory.CertifiedPsi q bs offers catalog table capture live} {vm : List Vm.Lowered}

theorem all_runs (env : Environment) (control : Control.check c ms vm = true)
    (ok : check q table ms published installed = true) :
    let code := Control.link table ms
    Mandatory.launch q bs offers catalog table capture live = some c.val ∧
    published = installed ∧
    (∃ d t, ExitWire.decode? c.val.bytes = some d ∧ Matches q table ms installed d t) ∧
    Vm.ManifestReach c env code vm (initial code c.val.entry) ∧
    (∀ s, Vm.ManifestReach c env code vm s ↔ Cursor.Reach c env code s) ∧
    ∀ s, Vm.ManifestReach c env code vm s →
      capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨same, d, t, read, matched⟩ := origin ok
  obtain ⟨_, issued, _, _, _, start, equiv, safe⟩ :=
    ExitLinks.all_runs env control (Bool.and_eq_true _ _ |>.mp ok).1
  have eq := (safe _ start).2.1
  refine ⟨issued, same, ⟨d,t,eq ▸ read,matched⟩, start, equiv, ?_⟩
  intro s run
  obtain ⟨cap, bytes, entry, _, _, rest⟩ := safe s run
  exact ⟨cap,bytes,entry,rest⟩

-- Account for the whole typed inventory, including unreachable calls.
-- A zero declaration count is a fact read at a specific position, never
-- the fallback when the decoder does not understand the artifact.
def EmptyTable (q : Request) (offers : Offers) (table : Bindings)
    (ms : List Control.Description) (published installed : ExitLinks.Links) (pos : Nat) : Prop :=
  q.bytes.extract pos (pos + 4) = ByteArray.mk #[0,0,0,0] ∧
  sites (ms.map Control.inventory) = [] ∧ ExitLinks.ids ms = [] ∧
  offers = [] ∧ table = [] ∧ published = [] ∧ installed = []

instance (q offers table ms published installed pos) :
    Decidable (EmptyTable q offers table ms published installed pos) := by
  unfold EmptyTable
  infer_instance

def covers (q : Request) (offers : Offers) (table : Bindings)
    (ms : List Control.Description) (published installed : ExitLinks.Links) : Bool :=
  match ExitWire.catalog? q.bytes with
  | none => false
  | some (.empty entry pos) => decide (entry = q.entry ∧
      EmptyTable q offers table ms published installed pos)
  | some (.exits _) =>
      decide (sites (ms.map Control.inventory) =
        (ExitLinks.ids ms).map fun id => Control.slotKey id true) &&
      check q table ms published installed

def Covered (q : Request) (offers : Offers) (table : Bindings)
    (ms : List Control.Description) (published installed : ExitLinks.Links) : Prop :=
  (∃ pos, ExitWire.catalog? q.bytes = some (.empty q.entry pos) ∧
    EmptyTable q offers table ms published installed pos) ∨
  (∃ d t, ExitWire.catalog? q.bytes = some (.exits d) ∧
    sites (ms.map Control.inventory) = ((ExitLinks.ids ms).map fun id => Control.slotKey id true) ∧
    published = installed ∧ Matches q table ms installed d t)

theorem coverage (ok : covers q offers table ms published installed = true) :
    Covered q offers table ms published installed := by
  unfold covers at ok
  split at ok
  · contradiction
  next entry pos read =>
    obtain ⟨rfl, rest⟩ := of_decide_eq_true ok
    exact .inl ⟨pos,read,rest⟩
  next d read =>
    obtain ⟨onlyExits, valid⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨same, got, t, decoded, matched⟩ := origin valid
    simp [ExitWire.decode?, read] at decoded
    subst got
    exact .inr ⟨d,t,read,of_decide_eq_true onlyExits,same,matched⟩

theorem unsupported (h : ExitWire.catalog? q.bytes = none) :
    covers q offers table ms published installed = false := by
  simp [covers, h]

-- Neither erased links nor a different installation can turn an exit
-- image into an absence witness.
theorem nonempty {decl : Declarations}
    (read : ExitWire.catalog? q.bytes = some (.exits decl))
    (ok : covers q offers table ms published installed = true) :
    decl.publicId ∈ ExitLinks.ids ms ∧ decl.primitive ∈ ExitLinks.ids ms ∧
    published = installed ∧ installed ≠ [] := by
  rcases coverage ok with ⟨pos, empty, _⟩ | ⟨x, t, found, _, same, matched⟩
  · simp [read] at empty
  simp [read] at found
  subst x
  obtain ⟨_,_,_,_,_,pub,prim,_,links,_⟩ := matched
  refine ⟨pub, prim, same, ?_⟩
  intro absent
  rw [links] at absent
  simp [expected] at absent
  simp [absent] at pub

theorem covered_runs (env : Environment) (control : Control.check c ms vm = true)
    (ok : covers q offers table ms published installed = true) :
    let code := Control.link table ms
    Mandatory.launch q bs offers catalog table capture live = some c.val ∧
    Vm.ManifestReach c env code vm (initial code c.val.entry) ∧
    (∀ s, Vm.ManifestReach c env code vm s ↔ Cursor.Reach c env code s) ∧
    ∀ s, Vm.ManifestReach c env code vm s →
      capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
      Covered ⟨c.val.bytes,c.val.entry⟩ offers table ms published installed ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨launch, start, equiv, _⟩ := Control.all_runs env (ms := ms) (vm := vm) ⟨c,control⟩
  refine ⟨launch,start,equiv,?_⟩
  intro s run
  obtain ⟨cap, bytes, entry, _, _, safe⟩ := Control.replay_safe control run
  exact ⟨cap,bytes,entry,by rw [← bytes, ← entry]; exact coverage ok,safe⟩

#print axioms coverage
#print axioms unsupported
#print axioms nonempty
#print axioms covered_runs

#print axioms origin
#print axioms unique
#print axioms transfer
#print axioms all_runs

end Omega.Synchronization.Compiler.ExitOrigin
