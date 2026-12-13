import Refinement

namespace Omega.Synchronization.Continuation

-- Missing or ambiguous parents remain unknown at every later merge.
def parentStep (prior incoming : Option Nat) : Option Nat :=
  if prior != incoming then none else prior

def wholeBorrow (empty owned : Bool) (place : Nat) : Option Nat :=
  if empty && !owned then some place else none

theorem parents_exact (first : Option Nat) (rest : List (Option Nat)) (id : Nat) :
    rest.foldl parentStep first = some id ↔ ∀ x ∈ first :: rest, x = some id := by
  induction rest generalizing first with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons, ih]
    simp only [List.forall_mem_cons, parentStep]
    by_cases eq : first = head
    · simp [eq]
    · simp [eq]
      intro a b
      exact (eq (a.trans b.symm)).elim

structure Argument where
  empty : Bool
  owned : Bool
  place : Nat

def parent (a : Argument) := wholeBorrow a.empty a.owned a.place

theorem all_whole (a : Argument) (rest : List Argument) (id : Nat)
    (promote : (rest.map parent).foldl parentStep (parent a) = some id) :
    ∀ arg ∈ a :: rest, arg.empty = true ∧ arg.owned = false ∧ arg.place = id := by
  intro arg mem
  have present : parent arg ∈ parent a :: rest.map parent := List.mem_map_of_mem mem
  have exactParent := (parents_exact _ _ _).mp promote _ present
  unfold parent wholeBorrow at exactParent
  split at exactParent
  · rename_i condition
    simp at condition
    exact ⟨condition.1, condition.2, Option.some.inj exactParent⟩
  · contradiction

-- Self-hosted scans visit instructions in descending order. A forward
-- branch graph alone cannot close a live call or worker boundary.
def reenters (op : Nat) : Bool :=
  op == 13 || op == 111 || op == 150 || op == 174 || op == 152 ||
  op == 121 || op == 122 || op == 123 || op == 124

def observe (calls live : Bool) (op : Nat) := calls || (live && reenters op)

def scanCalls (code : List (Bool × Nat)) (initial : Bool) : Bool :=
  code.foldl (fun calls row => observe calls row.1 row.2) initial

theorem calls_exact (code : List (Bool × Nat)) (initial : Bool) :
    scanCalls code initial = true ↔
    initial = true ∨ ∃ op, (true, op) ∈ code ∧ reenters op = true := by
  induction code generalizing initial with
  | nil => simp [scanCalls]
  | cons row code ih =>
    rcases row with ⟨live, op⟩
    change scanCalls code (observe initial live op) = true ↔ _
    rw [ih]
    cases live <;> simp [observe, or_and_right, exists_or, or_assoc]

def leaf (retained calls forward : Bool) : Bool := !retained && !calls && forward

theorem worker_not_leaf (code : List (Bool × Nat)) (retained forward : Bool) (op : Nat)
    (live : (true, op) ∈ code) (worker : op = 121 ∨ op = 122 ∨ op = 123 ∨ op = 124) :
    leaf retained (scanCalls code false) forward = false := by
  have enters : reenters op = true := by
    rcases worker with rfl | rfl | rfl | rfl <;> decide
  have seen := (calls_exact code false).mpr (.inr ⟨op, live, enters⟩)
  simp [leaf, seen]

#print axioms parents_exact
#print axioms all_whole
#print axioms calls_exact
#print axioms worker_not_leaf

-- A closed replay may elide a direct call from the reentry scan only
-- when the matching image contains exactly one live unit return.
structure Header where
  first : Nat
  count : Nat
  blocks : Nat
  result : Nat
  params : Nat

structure ProgressRow where
  owner : Nat
  op : Nat
  arg : Nat
  flags : Nat

structure Image where
  count : Nat
  headers : Nat → Header
  insts : Nat → ProgressRow

structure Call where
  live : Bool
  op : Nat
  result : Nat
  callee : Nat
  argc : Nat

def unitReturn (image : Image) (x : Call) : Bool :=
  let h := image.headers x.callee
  let r := image.insts h.first
  x.op == 13 && x.result == 1 && decide (0 < x.callee) && decide (x.callee < 4096) &&
    h.count == 1 && h.blocks == 1 && h.result == 1 && h.params == x.argc &&
    decide (0 < h.first) && decide (h.first ≤ image.count) && decide (h.first < 2048) &&
    r.owner == x.callee && r.op == 6 && r.arg == 0 && (r.flags &&& 1) == 0

def checkedStep (image : Image) (matched calls : Bool) (x : Call) : Bool :=
  calls || (x.live && (reenters x.op && !(matched && unitReturn image x)))

def checkedScan (image : Image) (matched : Bool) (code : List Call) (initial : Bool) : Bool :=
  code.foldl (checkedStep image matched) initial

theorem checked_exact (image : Image) (matched : Bool) (code : List Call) (initial : Bool) :
    checkedScan image matched code initial =
      scanCalls (code.map fun x => (x.live && !(matched && unitReturn image x), x.op)) initial := by
  induction code generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons]
    change checkedScan _ _ xs (checkedStep _ _ _ _) = scanCalls _ (observe _ _ _)
    rw [ih]
    unfold checkedStep observe
    cases x.live <;> cases reenters x.op <;> cases (matched && unitReturn image x) <;> rfl

theorem leaf_exception {image : Image} {matched retained forward : Bool} {code : List Call}
    (ok : leaf retained (checkedScan image matched code false) forward = true)
    {x : Call} (mem : x ∈ code) (live : x.live = true) (enters : reenters x.op = true) :
    let h := image.headers x.callee
    let r := image.insts h.first
    matched = true ∧ x.op = 13 ∧ x.result = 1 ∧ 0 < x.callee ∧ x.callee < 4096 ∧
    h.count = 1 ∧ h.blocks = 1 ∧ h.result = 1 ∧ h.params = x.argc ∧
    0 < h.first ∧ h.first ≤ image.count ∧ h.first < 2048 ∧ r.owner = x.callee ∧
    r.op = 6 ∧ r.arg = 0 ∧ (r.flags &&& 1) = 0 := by
  have exactRow : (matched && unitReturn image x) = true := by
    apply Classical.byContradiction
    intro missing
    rw [checked_exact] at ok
    have seen := (calls_exact
      (code.map fun y => (y.live && !(matched && unitReturn image y), y.op)) false).mpr
      (.inr ⟨x.op, List.mem_map.mpr ⟨x, mem, by rw [live, Bool.eq_false_iff.mpr missing]; rfl⟩, enters⟩)
    rw [seen] at ok
    simp [leaf] at ok
  simpa [unitReturn, and_assoc] using exactRow

#print axioms checked_exact
#print axioms leaf_exception

-- Allocation-level facts are guarantees. A choice describes all homes
-- still possible on this path. An external input has no local ID.
namespace Homes

abbrev Home := Option Nat
inductive Root where
  | one (home : Home)
  | choice (homes : List Home)

def candidates : Root → List Home
  | .one h => [h]
  | .choice hs => hs

def whole (root : Root) (emptyPath : Bool) : Option Nat :=
  match root with
  | .one h => if emptyPath then h else none
  | .choice _ => none

def mark (known : List Nat) (root : Root) (emptyPath : Bool) : List Nat :=
  match whole root emptyPath with
  | some id => if !known.contains id then known ++ [id] else known
  | none => known

def external : Root → Bool
  | .one h => h.isNone
  | .choice hs => !hs.isEmpty && hs.all fun h => h.isNone

def asynchronous (known : List Nat) (root : Root) : Bool :=
  if known.isEmpty then false else
    match root with
    | .one h => h.any fun id => known.contains id
    | .choice hs => !hs.isEmpty && hs.all fun h => h.any fun id => known.contains id

theorem mark_sound {known exposed : List Nat} {r : Root} {emptyPath : Bool} {h : Home}
    (before : known ⊆ exposed) (selected : h ∈ candidates r)
    (worker : ∀ id, h = some id → emptyPath = true → id ∈ exposed) :
    mark known r emptyPath ⊆ exposed := by
  cases r with
  | choice => exact before
  | one actual =>
    simp [candidates] at selected
    subst actual
    cases h with
    | none => cases emptyPath <;> simpa [mark, whole] using before
    | some id =>
      cases emptyPath with
      | false => simpa [mark, whole] using before
      | true =>
        simp only [mark, whole, ↓reduceIte]
        split
        · intro x mem
          simp at mem
          rcases mem with knownX | rfl
          · exact before knownX
          · exact worker _ rfl rfl
        · exact before

theorem selected_sound {known exposed : List Nat} {r : Root} {h : Home} {library : Bool}
    (valid : known ⊆ exposed) (selected : h ∈ candidates r)
    (defer : asynchronous known r || (library && external r)) :
    (∃ id, h = some id ∧ id ∈ exposed) ∨ (library = true ∧ h = none) := by
  have localHit (hit : (h.any fun id => known.contains id) = true) :
      ∃ id, h = some id ∧ id ∈ exposed := by
    cases h with
    | none => contradiction
    | some id => exact ⟨id, rfl, valid (by simpa using hit)⟩
  rcases Bool.or_eq_true_iff.mp defer with knownHit | outside
  · left
    apply localHit
    unfold asynchronous at knownHit
    split at knownHit
    · contradiction
    cases r with
    | one actual =>
      simp [candidates] at selected
      exact selected.symm ▸ knownHit
    | choice hs =>
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp knownHit).2 h selected
  · obtain ⟨lib, ext⟩ := Bool.and_eq_true_iff.mp outside
    refine .inr ⟨lib, ?_⟩
    cases r with
    | one actual => simp [candidates] at selected; simp [external] at ext; exact selected.trans ext
    | choice hs =>
      have noId := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ext).2 h selected
      simpa using noId

#print axioms mark_sound
#print axioms selected_sound
end Homes

-- A control position alone does not fix the contents of private storage.
-- At a cutoff, include the unfinished suffix of every suspended frame.
structure Key where
  machine : Nat
  block : Nat
  first : Nat
  deriving DecidableEq

abbrev Shared := List Nat
abbrev Table := Key → Option Shared
abbrev Row := Key × Shared

def Covers (table : Table) (row : Row) : Prop :=
  ∃ old, table row.1 = some old ∧ old ⊆ row.2

def skip (old incoming : Shared) : Bool :=
  old.all fun p => incoming.contains p

theorem skip_exact (old incoming : Shared) : skip old incoming = true ↔ old ⊆ incoming := by
  simp [skip, List.subset_def]

def merge (old : Option Shared) (incoming : Shared) : Shared :=
  match old with
  | none => incoming
  | some facts => facts.filter fun p => incoming.contains p

def update (table : Table) (row : Row) : Table :=
  fun key => if key = row.1 then some (merge (table key) row.2) else table key

structure Scan where
  checked : Key → Shared → Prop
  successors : Key → Shared → List Row

-- Finite successful runs. There is no constructor for abandoning a
-- pending item on a repeated control position or on resource exhaustion.
inductive Accepted (s : Scan) : Table → List Row → Prop where
  | done (t) : Accepted s t []
  | skip {t r pending} : Covers t r → Accepted s t pending → Accepted s t (r :: pending)
  | scan {t r pending} :
      s.checked r.1 (merge (t r.1) r.2) →
      Accepted s (update t r) (s.successors r.1 (merge (t r.1) r.2) ++ pending) →
      Accepted s t (r :: pending)

def Extends (final initial : Table) : Prop :=
  ∀ k facts, initial k = some facts → Covers final (k, facts)

def ClosedAt (s : Scan) (final : Table) (k : Key) (facts : Shared) : Prop :=
  s.checked k facts ∧ ∀ child ∈ s.successors k facts, Covers final child

theorem accepts_cover {s : Scan} {t : Table} {pending : List Row}
    (run : Accepted s t pending) :
    ∃ final, Extends final t ∧ (∀ r ∈ pending, Covers final r) ∧
      ∀ k facts, final k = some facts → t k = some facts ∨ ClosedAt s final k facts := by
  induction run with
  | done t =>
    exact ⟨t, fun _ facts h => ⟨facts, h, fun _ p => p⟩,
      fun _ h => False.elim (List.not_mem_nil h), fun _ _ h => .inl h⟩
  | @skip t r pending covered _ ih =>
    obtain ⟨final, ext, rest, closed⟩ := ih
    refine ⟨final, ext, ?_, closed⟩
    intro row mem
    rcases List.mem_cons.mp mem with eq | later
    · subst row
      obtain ⟨old, known, subset⟩ := covered
      obtain ⟨facts, lookup, smaller⟩ := ext _ _ known
      exact ⟨facts, lookup, fun _ h => subset (smaller h)⟩
    · exact rest _ later
  | @scan t r pending ok _ ih =>
    obtain ⟨final, ext, rest, closed⟩ := ih
    have changed : update t r r.1 = some (merge (t r.1) r.2) := by simp [update]
    obtain ⟨new, lookup, smaller⟩ := ext _ _ changed
    refine ⟨final, ?_, ?_, ?_⟩
    · intro k facts h
      by_cases eq : k = r.1
      · subst k
        refine ⟨new, lookup, ?_⟩
        rw [h] at smaller
        exact fun _ mem => (List.mem_filter.mp (smaller mem)).1
      · exact ext k facts (by simp [update, eq, h])
    · intro row mem
      rcases List.mem_cons.mp mem with eq | later
      · subst row
        refine ⟨new, lookup, ?_⟩
        cases known : t r.1 with
        | none => simpa [known, merge] using smaller
        | some facts =>
          rw [known] at smaller
          intro p mem
          simpa using (List.mem_filter.mp (smaller mem)).2
      · exact rest _ (List.mem_append_right _ later)
    · intro k facts h
      rcases closed _ _ h with old | verified
      · by_cases eq : k = r.1
        · subst k
          rw [changed] at old
          cases Option.some.inj old
          exact .inr ⟨ok, fun _ mem => rest _ (List.mem_append_left _ mem)⟩
        · exact .inl (by simpa [update, eq] using old)
      · exact .inr verified

-- Concrete states may contain arbitrary other storage and call frames.
-- Each scan must check the current suffix for every compatible state and
-- enumerate all further suffixes where an obligation might be encountered.
structure Semantics (s : Scan) where
  State : Type
  key : State → Key
  shared : State → Shared
  step : State → State → Prop
  stranded : State → Prop
  local_ok : ∀ x facts, facts ⊆ shared x → s.checked (key x) facts → ¬ stranded x
  follows : ∀ x y facts, facts ⊆ shared x → step x y →
    ∃ next, (key y, next) ∈ s.successors (key x) facts ∧ next ⊆ shared y

variable {s : Scan} (m : Semantics s)

inductive Reached (roots : List Row) : m.State → Prop where
  | start {x facts} : (m.key x, facts) ∈ roots → facts ⊆ m.shared x → Reached roots x
  | next {x y} : Reached roots x → m.step x y → Reached roots y

theorem suffix_safe {roots : List Row} (run : Accepted s (fun _ => none) roots)
    {x} (path : Reached m roots x) : ¬ m.stranded x := by
  obtain ⟨t, _, start, done⟩ := accepts_cover run
  have checked : ∀ k facts, t k = some facts → ClosedAt s t k facts :=
    fun k facts h => (done k facts h).resolve_left (by simp)
  have covered : Covers t (m.key x, m.shared x) := by
    induction path with
    | start root subset =>
      obtain ⟨a, h, small⟩ := start _ root
      exact ⟨a, h, fun _ mem => subset (small mem)⟩
    | @next x y _ step ih =>
      obtain ⟨a, h, small⟩ := ih
      obtain ⟨next, mem, subset⟩ := m.follows x y a small step
      obtain ⟨b, known, smaller⟩ := (checked _ _ h).2 _ mem
      exact ⟨b, known, fun _ p => subset (smaller p)⟩
  obtain ⟨a, h, small⟩ := covered
  exact m.local_ok x a small (checked _ _ h).1

open Refinement

-- This is a model for the selected private suffix only. A stuck group
-- in the implementation must be reflected as a stranded private wait.
def system (start : m.State) : System where
  State := m.State
  Participant := Unit
  initial := start
  step := m.step
  blocked x _ _ := m.stranded x

theorem compiled {impl : System} {roots : List Row} {start : m.State}
    (pass : Simulation impl (system m start))
    (run : Accepted s (fun _ => none) roots)
    (initial : Reached m roots start) : Free impl := by
  apply preserves pass
  intro last path group closed w member
  have reached : Reached m roots last := by
    clear closed
    induction path with
    | refl => exact initial
    | next _ step ih => exact .next ih step
  exact suffix_safe m run reached (closed w member)

#print axioms compiled
#print axioms skip_exact
#print axioms accepts_cover
#print axioms suffix_safe
-- Instantiate the suffix theorem for block edges. Places are names,
-- homes are runtime allocations, and a loop can give a name a new home.
namespace Aliases

structure State where
  atKey : Key
  live : List Nat
  home : Nat → Nat
  exposed : List Nat

def actual (x : State) : Shared :=
  x.live.filter fun p => x.exposed.contains (x.home p)

structure Edge where
  target : Key
  rebound : List Nat
  bindings : List (Nat × Argument)

def passes (a : Argument) (facts : Shared) : Bool :=
  (parent a).any fun place => facts.contains place

-- Read every source from the predecessor, even if the edge redefines it.
def send (e : Edge) (facts : Shared) : Shared :=
  facts.filter (fun p => !e.rebound.contains p) ++
    (e.bindings.filter fun pair => passes pair.2 facts).map Prod.fst

-- This is the part of a runtime transition needed for alias transfer.
-- The new homes of local results and owned values are unconstrained.
structure Move (x y : State) (e : Edge) : Prop where
  target : y.atKey = e.target
  stable : x.exposed ⊆ y.exposed
  retained : ∀ p ∈ x.live, p ∉ e.rebound → p ∈ y.live ∧ y.home p = x.home p
  borrowed : ∀ p a, (p, a) ∈ e.bindings → a.empty = true → a.owned = false →
    p ∈ y.live ∧ y.home p = x.home a.place

theorem transfer {x y : State} {e : Edge} {facts : Shared} (step : Move x y e)
    (valid : facts ⊆ actual x) : send e facts ⊆ actual y := by
  intro p mem
  unfold send at mem
  rcases List.mem_append.mp mem with kept | bound
  · simp at kept
    have old := valid kept.1
    simp [actual] at old
    obtain ⟨live, same⟩ := step.retained p old.1 kept.2
    simp [actual, live, same, step.stable old.2]
  · obtain ⟨⟨q, a⟩, present, rfl⟩ := List.mem_map.mp bound
    simp [passes, parent, wholeBorrow] at present
    rcases present with ⟨binding, yes⟩
    by_cases whole : a.empty = true ∧ a.owned = false
    · obtain ⟨live, same⟩ := step.borrowed q a binding whole.1 whole.2
      have old := valid (show a.place ∈ facts by simpa [whole] using yes)
      simp [actual] at old
      simp [actual, live, same, step.stable old.2]
    · simp [whole] at yes

structure Program where
  needs : Key → Shared
  edges : Key → List Edge

def scan (p : Program) : Scan where
  checked k facts := p.needs k ⊆ facts
  successors k facts := (p.edges k).map fun e => (e.target, send e facts)

def semantics (p : Program) : Semantics (scan p) where
  State := State
  key := State.atKey
  shared := actual
  step x y := ∃ e ∈ p.edges x.atKey, Move x y e
  stranded x := ¬ p.needs x.atKey ⊆ actual x
  local_ok _ _ valid checked := fun fails => fails (fun _ h => valid (checked h))
  follows x y facts valid := by
    rintro ⟨e, member, step⟩
    exact ⟨send e facts, List.mem_map.mpr ⟨e, member, by rw [step.target]⟩,
      transfer step valid⟩

theorem no_false_sharing {p : Program} {roots : List Row} {x : State}
    (pass : Accepted (scan p) (fun _ => none) roots)
    (reached : Reached (semantics p) roots x) :
    ∀ place ∈ p.needs x.atKey, x.home place ∈ x.exposed := by
  have valid : p.needs x.atKey ⊆ actual x :=
    Classical.byContradiction (suffix_safe (semantics p) pass reached)
  intro place needed
  have seen := valid needed
  simp [actual] at seen
  exact seen.2

#print axioms transfer
#print axioms no_false_sharing
end Aliases

-- An accepted leaf has a finite bound even for nondeterministic branches.
-- A transition can use any instruction in the block, not just its last.
namespace Forward

structure Inst where
  op : Nat
  arg0 : Nat
  arg1 : Nat
  imm : Nat

def target (block dest count : Nat) : Bool :=
  decide (block < dest) && decide (dest ≤ count)

def check (block count : Nat) (i : Inst) : Bool :=
  if i.op == 12 then target block i.arg0 count
  else if i.op == 11 then target block i.arg1 count && target block i.imm count
  else true

def jumps (i : Inst) (dest : Nat) : Prop :=
  (i.op = 12 ∧ dest = i.arg0) ∨ (i.op = 11 ∧ (dest = i.arg1 ∨ dest = i.imm))

theorem forward (block count : Nat) (row : List Inst)
    (pass : row.all (check block count) = true)
    {i : Inst} {dest : Nat} (mem : i ∈ row) (taken : jumps i dest) :
    block < dest ∧ dest ≤ count := by
  have ok := List.all_eq_true.mp pass i mem
  rcases taken with ⟨op, rfl⟩ | ⟨op, rfl | rfl⟩ <;>
    simp [check, target, op] at ok
  · exact ok
  · exact ok.1
  · exact ok.2

structure Graph where
  count : Nat
  limit : Nat
  code : Nat → List Inst
  checked : ∀ b, b ≤ count → (code b).all (check b count) = true

structure Pc where
  block : Nat
  left : Nat

variable (g : Graph)

inductive Step : Pc → Pc → Prop where
  | advance {b n} : Step ⟨b, n+1⟩ ⟨b, n⟩
  | fall {b n size} : b+1 ≤ g.count → size ≤ g.limit → Step ⟨b, n⟩ ⟨b+1, size⟩
  | branch {b n size dest i} : b ≤ g.count → i ∈ g.code b → jumps i dest →
      size ≤ g.limit → Step ⟨b, n⟩ ⟨dest, size⟩

def rank (pc : Pc) : Nat := (g.count - pc.block) * (g.limit + 1) + pc.left

theorem descends {x y : Pc} (step : Step g x y) : rank g y < rank g x := by
  have across (b d n size : Nat) (later : b < d) (last : d ≤ g.count) (small : size ≤ g.limit) :
      rank g ⟨d, size⟩ < rank g ⟨b, n⟩ := by
    have le : g.count - d + 1 ≤ g.count - b := by omega
    have bound := Nat.mul_le_mul_right (g.limit + 1) le
    rw [Nat.add_mul, Nat.one_mul] at bound
    simp only [rank]
    omega
  cases step with
  | advance => simp [rank]
  | fall last small => exact across _ _ _ _ (Nat.lt_succ_self _) last small
  | branch valid mem taken small =>
    have later := forward _ _ _ (g.checked _ valid) mem taken
    exact across _ _ _ _ later.1 later.2 small

theorem bounded (path : Nat → Pc) (length : Nat)
    (steps : ∀ n < length, Step g (path n) (path (n+1))) :
    length + rank g (path length) ≤ rank g (path 0) := by
  induction length with
  | zero => simp
  | succ n ih =>
    have prev := ih fun i h => steps i (by omega)
    have dec := descends g (steps n (by omega))
    omega

#print axioms forward
#print axioms descends
#print axioms bounded
end Forward

end Omega.Synchronization.Continuation

namespace Omega.Synchronization.PrivateReplay

-- Self-hosted replay follows a single concrete path through private cells.
-- A nested return still has a caller. Only a root return can finish the run.
def allowed (remaining : Nat) (inBody : Bool) (steps depth : Nat) : Bool :=
  decide (remaining > 0) && inBody && decide (steps < 8192) && decide (depth ≤ 8192)

def root (isReturn : Bool) (depth : Nat) : Bool :=
  isReturn && (depth == 0)

def select (valid cont result again : Bool) : Bool :=
  if valid then if cont then again else result else false

structure Execution where
  State : Type
  inBody : State → Bool
  depth : State → Nat
  steps : State → Nat
  isReturn : State → Bool
  result : State → Bool
  cont : State → Bool
  next : State → State
  -- A failed instruction cannot report a successful final result.
  terminal : ∀ x, cont x = false → result x = true → root (isReturn x) (depth x) = true

variable (e : Execution)

def run (x : e.State) : Nat → Bool
  | 0 => select (allowed 0 (e.inBody x) (e.steps x) (e.depth x)) (e.cont x) (e.result x) false
  | n + 1 => select (allowed (n+1) (e.inBody x) (e.steps x) (e.depth x)) (e.cont x)
      (e.result x) (run (e.next x) n)

def Valid (x : e.State) : Prop :=
  e.inBody x = true ∧ e.steps x < 8192 ∧ e.depth x ≤ 8192

inductive Complete : e.State → Nat → Prop where
  | finish {x} : Valid e x → e.cont x = false → e.result x = true →
      e.isReturn x = true → e.depth x = 0 → Complete x 1
  | follow {x n} : Valid e x → e.cont x = true → Complete (e.next x) n →
      Complete x (n+1)

theorem reaches_root {x fuel} (pass : run e x fuel = true) :
    ∃ n, n ≤ fuel ∧ Complete e x n := by
  induction fuel generalizing x with
  | zero => simp [run, select, allowed] at pass
  | succ fuel ih =>
    have valid : Valid e x := by
      unfold run select at pass
      split at pass
      · rename_i guard
        simp [allowed] at guard
        exact ⟨guard.1.1, guard.1.2, guard.2⟩
      · contradiction
    cases cont : e.cont x with
    | true =>
      have tail : run e (e.next x) fuel = true := by
        simpa [run, select, allowed, cont, valid.1, valid.2.1, valid.2.2] using pass
      obtain ⟨n, bound, done⟩ := ih tail
      exact ⟨n+1, Nat.succ_le_succ bound, .follow valid cont done⟩
    | false =>
      have result : e.result x = true := by
        simpa [run, select, allowed, cont, valid.1, valid.2.1, valid.2.2] using pass
      have final := e.terminal x cont result
      simp [root] at final
      exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), .finish valid cont result final.1 final.2⟩

open Refinement

-- Any invalid position or non-returning halt is conservatively blocked.
-- This private model has one participant. Relating arbitrary shared
-- memory to this deterministic execution would need a separate argument.
def system (start : e.State) : System where
  State := e.State
  Participant := Unit
  initial := start
  step x y := e.cont x = true ∧ y = e.next x
  blocked x _ _ := ¬ (Valid e x ∧
    (e.cont x = true ∨ (e.result x = true ∧ e.isReturn x = true ∧ e.depth x = 0)))

theorem compiled {impl : System} {start fuel}
    (pass : Simulation impl (system e start))
    (ok : run e start fuel = true) : Free impl := by
  apply preserves pass
  intro last path group closed w member
  have remaining : ∃ n, Complete e last n := by
    clear closed
    induction path with
    | refl =>
      obtain ⟨n, _, h⟩ := reaches_root e ok
      exact ⟨n, h⟩
    | next _ step ih =>
      obtain ⟨n, before⟩ := ih
      obtain ⟨cont, rfl⟩ := step
      cases before with
      | finish _ stopped => simp [stopped] at cont
      | follow _ _ after => exact ⟨_, after⟩
  obtain ⟨_, after⟩ := remaining
  apply closed w member
  cases after with
  | finish valid _ result ret depth => exact ⟨valid, .inr ⟨result, ret, depth⟩⟩
  | follow valid cont _ => exact ⟨valid, .inl cont⟩

#print axioms compiled
#print axioms reaches_root
end Omega.Synchronization.PrivateReplay
