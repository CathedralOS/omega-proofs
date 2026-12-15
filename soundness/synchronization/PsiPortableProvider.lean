import PsiMandatory

namespace Omega.Synchronization.Compiler.PortableProvider
open NativeInput (Input)
open Mandatory (Boundary)

-- This is a finite projection of one checked module. The decoder, identity
-- lookups, operation rows and classification of non-provider declarations
-- remain trusted. A provider with synchronous entries cannot be caller-owned.
inductive Kind where
  | provider
  | other (classification : Boundary)
  deriving DecidableEq

structure Requirement where
  id : Nat
  owner : Option Nat
  kind : Kind
  entries : List Nat

structure Machine where
  id : Nat
  rows : List Input

structure Catalog where
  requirements : List Requirement
  candidates : List (Nat × Nat)
  services : List Nat
  machines : List Machine
  globals : List Input

def lookup (c : Catalog) (id : Nat) : Option Requirement :=
  c.requirements.find? fun d => d.id == id

def classify (d : Requirement) : Boundary :=
  match d.kind with
  | .provider => if d.entries.isEmpty then .ordinary else .reentrant
  | .other result => result

def decls (c : Catalog) : Mandatory.Declarations :=
  fun id => (lookup c id).map classify

def rows (c : Catalog) : List Input :=
  c.globals ++ c.machines.flatMap Machine.rows

def localProvider (c : Catalog) (d : Requirement) : Bool :=
  let matchesId := c.candidates.filter fun pair => pair.1 == d.id
  decide (d.kind = .provider) && !matchesId.isEmpty &&
    matchesId.all fun pair => c.machines.any fun m => m.id == pair.2

def localService (c : Catalog) (s : Nat) : Bool :=
  let owned := c.requirements.filter fun d => d.owner == some s
  c.services.contains s && !owned.isEmpty &&
    owned.all fun d => d.entries.isEmpty && localProvider c d

def choice (c : Catalog) (id : Nat) : Bool :=
  match lookup c id with
  | none => false
  | some d => !d.entries.isEmpty && localProvider c d && d.entries.all (localService c)

-- Existential availability alone is insufficient. Every candidate must
-- name a retained machine, including candidates the host will never pick.
def Local (c : Catalog) (d : Requirement) : Prop :=
  d.kind = .provider ∧
  (∃ p ∈ c.candidates, p.1 = d.id) ∧
  ∀ p ∈ c.candidates, p.1 = d.id → ∃ m ∈ c.machines, m.id = p.2

def Closed (c : Catalog) (s : Nat) : Prop :=
  s ∈ c.services ∧ (∃ d ∈ c.requirements, d.owner = some s) ∧
  ∀ d ∈ c.requirements, d.owner = some s → d.entries = [] ∧ Local c d

def Pending (c : Catalog) (id : Nat) : Prop :=
  ∃ d, lookup c id = some d ∧ d.entries ≠ [] ∧ Local c d ∧
    ∀ s ∈ d.entries, Closed c s

private theorem nonempty_filter {α : Type} {xs : List α} {p : α → Bool} :
    (xs.filter p).isEmpty = false ↔ ∃ x ∈ xs, p x = true := by
  simp [List.filter_eq_nil_iff]

theorem local_iff {c d} : localProvider c d = true ↔ Local c d := by
  simp only [localProvider, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    nonempty_filter, List.all_eq_true, List.any_eq_true, List.mem_filter, beq_iff_eq,
    and_imp, and_assoc, Local]

theorem service_iff {c s} : localService c s = true ↔ Closed c s := by
  simp only [localService, Bool.and_eq_true, Bool.not_eq_true', nonempty_filter,
    List.contains_iff_mem, List.all_eq_true, List.mem_filter, beq_iff_eq,
    List.isEmpty_iff, local_iff, and_imp, and_assoc, Closed]

theorem choice_iff {c id} : choice c id = true ↔ Pending c id := by
  unfold choice Pending
  cases lookup c id <;> simp [local_iff, service_iff, List.all_eq_true, and_assoc]

-- The additional disjunct exists only at serialization. Native lowering
-- uses Mandatory.publish and the interpreter uses Mandatory.screen.
def artifactRow (c : Catalog) (r : Input) : Bool :=
  Mandatory.hardware r || Mandatory.permitted (decls c) r ||
    match r with
    | .call id => choice c id
    | _ => false

def serialize (c : Catalog) : Bool := (rows c).all (artifactRow c)

theorem serialize_iff {c} : serialize c = true ↔
    ∀ r ∈ rows c, Mandatory.hardware r = true ∨ Mandatory.permitted (decls c) r = true ∨
      ∃ id, r = .call id ∧ Pending c id := by
  unfold serialize
  rw [List.all_eq_true]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  cases r <;> simp [artifactRow, choice_iff, or_assoc]

theorem all_bodies {c} (ok : serialize c = true) {m} (mem : m ∈ c.machines) :
    m.rows.all (artifactRow c) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact List.all_eq_true.mp ok r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, mem, hr⟩))

theorem choice_refused {c id} (pending : Pending c id) (site : Input.call id ∈ rows c) :
    Mandatory.publish (decls c) (rows c) = false ∧
    Mandatory.screen (decls c) (rows c) = false := by
  obtain ⟨d, found, sync, ⟨kind, _⟩, _⟩ := pending
  have denied : decls c id = some .reentrant := by
    simp [decls, found, classify, kind, sync]
  constructor
  · apply Bool.eq_false_iff.mpr
    intro ok
    have h := Mandatory.publish_safe ok site rfl
    simp [Mandatory.permitted, denied] at h
  · exact Mandatory.no_reentry (by simp [denied]) (by simp [denied]) (Or.inl site)

-- A difference from the native screen is possible exactly at a pending
-- call. In particular, no process exit or unsupported row gains permission.
theorem exception_iff {c} (ok : serialize c = true) :
    Mandatory.publish (decls c) (rows c) = false ↔
      ∃ id, Input.call id ∈ rows c ∧ Pending c id := by
  constructor
  · intro refused
    apply Classical.byContradiction
    intro absent
    apply Bool.eq_false_iff.mp refused
    apply List.all_eq_true.mpr
    intro r mem
    apply Bool.or_eq_true _ _ |>.mpr
    rcases serialize_iff.mp ok r mem with hw | allowed | ⟨id, rfl, pending⟩
    · exact Or.inl hw
    · exact Or.inr allowed
    · exact False.elim (absent ⟨id, mem, pending⟩)
  · rintro ⟨id, site, pending⟩
    exact (choice_refused pending site).1

open Hosted Hosted.Link Serial

-- Installation reprojects the requested bytes and root, never a producer
-- verdict. Faithful decoding and correspondence to the hosted bodies and
-- offers remain external obligations. The installed image still needs replay.
def checkedLaunch (project : Request → Catalog) (q : Request) (bs : List Body)
    (offers : Offers) (descs : List Nat) (table : Bindings) (capture : Option Installation)
    (live : Nat → Bool) : Option Installation :=
  let c := project q
  if Mandatory.screen (decls c) (rows c) then
    Mandatory.launch q bs offers descs table capture live
  else none

variable {project : Request → Catalog} {q : Request} {bs : List Body} {offers : Offers}
  {descs : List Nat} {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
  {p : Installation}

theorem checkedLaunch_iff :
    checkedLaunch project q bs offers descs table capture live = some p ↔
      Mandatory.screen (decls (project q)) (rows (project q)) = true ∧
      capture = some p ∧ q.bytes.size ≠ 0 ∧ Gate.replay q bs offers descs table p live = true := by
  cases h : Mandatory.screen (decls (project q)) (rows (project q)) <;>
    simp [checkedLaunch, h, Mandatory.launch_iff]

theorem pending_no_install {id} (pending : Pending (project q) id)
    (site : Input.call id ∈ rows (project q)) :
    checkedLaunch project q bs offers descs table capture live = none := by
  simp [checkedLaunch, (choice_refused pending site).2]

-- Check that the portable-only branch is inhabited, and that no unused
-- candidate, nested service or process exit can hide in that branch.
private def sample : Catalog :=
  ⟨[⟨1, none, .provider, [7]⟩, ⟨2, some 7, .provider, []⟩],
    [(1, 10), (2, 20)], [7], [⟨10, [.other 0]⟩, ⟨20, []⟩], [.call 1]⟩

example : serialize sample = true ∧ Mandatory.publish (decls sample) (rows sample) = false ∧
    Mandatory.screen (decls sample) (rows sample) = false := by decide

example : serialize {sample with candidates := sample.candidates ++ [(2, 30)]} = false := by decide

example : serialize {sample with requirements :=
    [⟨1, none, .provider, [7]⟩, ⟨2, some 7, .provider, [7]⟩]} = false := by decide

example : serialize {sample with machines := [⟨10, []⟩, ⟨20, [.other 255]⟩]} = false := by decide

example : serialize {sample with globals := [.exit 1]} = false := by decide

#print axioms choice_iff
#print axioms serialize_iff
#print axioms all_bodies
#print axioms choice_refused
#print axioms exception_iff
#print axioms checkedLaunch_iff
#print axioms pending_no_install
end Omega.Synchronization.Compiler.PortableProvider
