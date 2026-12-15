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

#print axioms origin
#print axioms unique
#print axioms transfer
#print axioms all_runs

end Omega.Synchronization.Compiler.ExitOrigin
