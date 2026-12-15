import PsiSerialDispatch

namespace Omega.Synchronization.Compiler.Hosted

open Serial

-- A Rust match arm is an exact (tag, fact) pair with either an
-- unconditional result or a restriction to callers outside the live set.
abbrev Policy := List (Row × Bool)

def permitted (rules : Policy) (row : Row) (live : Bool) : Bool :=
  rules.any fun (key, dormant) => decide (row = key) && (!dormant || !live)

def reviewed : Policy :=
  [((0,0), false), ((121,1), false),
   ((71,9), false), ((72,9), false), ((73,9), false), ((74,9), false), ((75,9), false),
   ((111,10), false),
   ((38,2), false), ((38,3), false),
   ((38,4), false), ((38,5), false), ((38,6), false), ((38,8), false),
   ((38,11), false), ((38,12), false), ((38,13), false), ((127,14), false), ((38,253), true)]

-- Review also excludes duplicate patterns. Thus any matching arm is
-- exactly the first matching arm of the Rust table.
def review (rules : Policy) : Bool :=
  decide (rules = reviewed) && decide (rules.map Prod.fst).Nodup

theorem row_iff {rules} (ok : review rules = true) (r : Row) (live : Bool) :
    permitted rules r live = true ↔
    decode r ≠ .unknown ∨ (live = false ∧ r = (38,253)) := by
  have same := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  subst rules
  rcases r with ⟨tag, fact⟩
  simp [permitted, reviewed, decode]
  split <;> simp_all <;> grind (splits := 16)

-- The host proposes a live set by traversing the installation. Neither
-- its traversal order nor its completeness is a premise of the theorem.
structure Installation where
  bytes : ByteArray
  entry : Nat
  bodies : List Body
  descriptors : List Nat

def localCatalog (bs : List Body) (targets : List Nat) : Bool :=
  !targets.isEmpty && targets.all fun id => ((bs.filter Body.candidate).map Body.id).contains id

def projection (p : Installation) : List Nat :=
  (p.bodies.flatMap Body.rows).map Prod.fst

def checkRows (rules : Policy) (entry : Nat) (bodies : List Body) (live : Nat → Bool) : Bool :=
  let ids := bodies.map Body.id
  catalogClosed bodies live && !ids.contains 0 && decide ids.Nodup && ids.contains entry && live entry &&
  bodies.all fun b =>
    !b.rows.isEmpty &&
    b.calls.all (fun t => ids.contains t && (!live b.id || live t)) &&
    b.rows.all (fun r => permitted rules r (live b.id)) &&
    decide ((b.rows.countP fun r => decode r == .provider) ≤ b.calls.length)

def check (rules : Policy) (p : Installation) (live : Nat → Bool) : Bool :=
  ((p.bodies.all fun b => !computed b) || localCatalog p.bodies p.descriptors) &&
    checkRows rules p.entry p.bodies live

variable {rules : Policy} {p : Installation} {live : Nat → Bool}

theorem refines (table : review rules = true) (ok : check rules p live = true) :
    validate (projection p) p.entry p.bodies live = true := by
  replace ok := ((Bool.and_eq_true _ _).mp ok).2
  simp only [checkRows, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.or_eq_true] at ok
  have per := ok.2
  have known : ∀ b ∈ p.bodies, ∀ r ∈ b.rows,
      decode r ≠ .unknown ∨ (live b.id = false ∧ r = (38,253)) :=
    fun b mem r row => (row_iff table r _).mp ((per b mem).1.2 r row)
  have rows : accepts ((selected p.bodies live).map Prod.fst) (selected p.bodies live) = true := by
    apply exact_rows.mpr
    refine ⟨?_, rfl, ?_⟩
    · obtain ⟨b, mem, id⟩ := List.mem_map.mp (List.contains_iff_mem.mp ok.1.1.2)
      have present : b ∈ p.bodies.filter (fun b => live b.id) :=
        List.mem_filter.mpr ⟨mem, id.symm ▸ ok.1.2⟩
      obtain ⟨r, row⟩ := List.exists_mem_of_ne_nil b.rows (by simpa using (per b mem).1.1.1)
      have occurrence : r ∈ selected p.bodies live := List.mem_flatMap.mpr ⟨b, present, row⟩
      exact List.ne_nil_of_mem (List.mem_map_of_mem (f := Prod.fst) occurrence)
    · intro r mem
      obtain ⟨b, active, row⟩ := List.mem_flatMap.mp mem
      obtain ⟨body, used⟩ := List.mem_filter.mp active
      exact (known b body r row).resolve_right (fun h => Bool.false_ne_true (h.1.symm.trans used))
  simp only [validate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨ok.1.1.1.1.1, rfl⟩, ok.1.2⟩, ok.1.1.2⟩, fun b mem => (per b mem).1.1.2⟩,
    known⟩, fun b mem => (per b mem).2⟩, rows⟩

-- The admitted value owns its installation. There is no second executable,
-- set of providers or fresh projection parameter on the resume path.
structure Invocation where
  installed : Installation
  active : Nat → Bool

def prepare (rules : Policy) (artifact : ByteArray) (p : Installation)
    (live : Nat → Bool) : Option Invocation :=
  if artifact = p.bytes ∧ check rules p live then some ⟨p,live⟩ else none

theorem identity {artifact v} (ok : prepare rules artifact p live = some v) :
    v.installed = p ∧ v.active = live ∧ artifact = v.installed.bytes ∧ check rules p live = true := by
  unfold prepare at ok
  split at ok
  · cases ok; simp_all
  · contradiction

theorem standalone_safe {artifact v} (table : review rules = true)
    (ok : prepare rules artifact p live = some v)
    (env : Environment) {s : State}
    (path : Reachable env (selected v.installed.bodies v.active) s) :
    artifact = v.installed.bytes ∧ s ≠ .internal ∧ s ≠ .reentered := by
  obtain ⟨installed, active, bytes, checked⟩ := identity ok
  rw [installed, active] at path
  exact ⟨bytes, (graph_safe (refines table checked) env path).2⟩

-- Shape and resolution obligations are necessary even for programs
-- without a single synchronization effect.
def closed (p : Installation) (live : Nat → Bool) : Prop :=
  let ids := p.bodies.map Body.id
  0 ∉ ids ∧ ids.Nodup ∧ p.entry ∈ ids ∧ live p.entry = true ∧
    ∀ b ∈ p.bodies, b.rows ≠ [] ∧
      ∀ t ∈ b.calls, t ∈ ids ∧ (live b.id = true → live t = true)

theorem neutral_auto (table : review rules = true) (shape : closed p live)
    {summary} (absence : Compatibility.check summary (projection p) = true)
    (facts : ∀ b ∈ p.bodies, ∀ r ∈ b.rows, r.2 = 0) :
    prepare rules p.bytes p live = some ⟨p,live⟩ := by
  obtain ⟨valid, unique, entry, root, bounds⟩ := shape
  have zero : ∀ b ∈ p.bodies, ∀ r ∈ b.rows, r = (0,0) := by
    intro b body r row
    have member : r ∈ p.bodies.flatMap Body.rows := List.mem_flatMap.mpr ⟨b,body,row⟩
    exact Prod.ext ((Compatibility.absence_iff.mp absence).2.2 _
      (List.mem_map_of_mem (f := Prod.fst) member)) (facts b body r row)
  have none : (p.bodies.all fun b => !computed b) = true := by
    apply List.all_eq_true.mpr
    intro b mem
    have absent : (111,10) ∉ b.rows := fun h => by cases zero b mem _ h
    have empty : computed b = false := by
      apply Bool.eq_false_iff.mpr
      intro found
      obtain ⟨r, row, same⟩ := List.any_eq_true.mp found
      exact absent (of_decide_eq_true same ▸ row)
    simp [empty]
  have ok : check rules p live = true := by
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.or_eq_true _ _).mpr (.inl none), ?_⟩
    simp only [checkRows, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    refine ⟨⟨⟨⟨⟨(Bool.or_eq_true _ _).mpr (.inl none), ?_⟩, unique⟩, entry⟩, root⟩, ?_⟩
    · simpa using valid
    intro b mem
    refine ⟨⟨⟨by simpa using (bounds b mem).1, ?_⟩, ?_⟩, ?_⟩
    · intro t call
      obtain ⟨target, edge⟩ := (bounds b mem).2 t call
      exact ⟨target, by cases h : live b.id; exact Or.inl rfl; exact Or.inr (edge h)⟩
    · intro r row
      rw [zero b mem r row]
      exact (row_iff table _ _).mpr (Or.inl (by decide))
    · have none : b.rows.countP (fun r => decode r == .provider) = 0 := by
        apply List.countP_eq_zero.mpr
        intro r row
        rw [zero b mem r row]
        decide
      rw [none]
      exact Nat.zero_le _
  simp [prepare, ok]

theorem unknown_refused (table : review rules = true)
    {b : Body} (body : b ∈ p.bodies) {r} (row : r ∈ b.rows)
    (bad : decode r = .unknown) (unsupported : r ≠ (38,253) ∨ Called p.entry p.bodies b.id)
    (artifact : ByteArray) : prepare rules artifact p live = none := by
  unfold prepare
  split
  next h =>
    obtain ⟨unbound, dormant⟩ := exclusion (refines table h.2) body row bad
    exact False.elim (unsupported.elim (· unbound) dormant)
  · rfl

theorem mismatch {artifact : ByteArray} (changed : artifact ≠ p.bytes) :
    prepare rules artifact p live = none := by
  simp [prepare, changed]

-- A shared program may select host imports for other roots. A host
-- selection supplies no adapter by itself. Track every source of an
-- actual binding separately from reachability.
inductive Selection where
  | absent | host | completion | component | checked
  deriving DecidableEq

structure Slot where
  selection : Selection
  bound : Bool
  required : Bool
  descriptor : Bool
  arithmetic : Bool
  timer : Bool
  synchronous : Bool
  completion : Bool

def unbound (x : Slot) : Bool :=
  (x.selection == .absent || x.selection == .host) &&
    !x.bound && !x.required && !x.descriptor && !x.arithmetic && !x.timer && !x.synchronous && !x.completion

-- This is the residual arm for an ordinary boundary call, after the
-- checked-provider, exit and bound adapter branches have been attempted.
def unresolved (x : Slot) : Row :=
  (38, if unbound x then 253 else
    match x.selection with
    | .absent => 247
    | .host => 248
    | .completion => 249
    | .component => 250
    | .checked => 251)

theorem dormant (table : review rules = true) {artifact v}
    (ok : prepare rules artifact p live = some v)
    {b : Body} (body : b ∈ p.bodies) {x : Slot} (row : unresolved x ∈ b.rows) :
    (x.selection = .absent ∨ x.selection = .host) ∧
    x.bound = false ∧ x.required = false ∧ x.descriptor = false ∧
    x.arithmetic = false ∧ x.timer = false ∧ x.synchronous = false ∧ x.completion = false ∧
    ¬ Called p.entry p.bodies b.id := by
  have unknown : decode (unresolved x) = .unknown := by
    unfold unresolved
    split
    · rfl
    · cases x.selection <;> rfl
  have graph := refines table (identity ok).2.2.2
  obtain ⟨kind, unreachable⟩ := exclusion graph body row unknown
  unfold unresolved at kind
  split at kind
  next slot =>
    simp [unbound, and_assoc] at slot
    rcases slot with ⟨origin, a, b', c, d, e, f, g⟩
    exact ⟨origin, a, b', c, d, e, f, g, unreachable⟩
  next => cases h : x.selection <;> simp [h] at kind

#print axioms dormant
#print axioms neutral_auto
#print axioms unknown_refused
#print axioms mismatch

#print axioms row_iff
#print axioms refines
#print axioms identity
#print axioms standalone_safe

end Omega.Synchronization.Compiler.Hosted
