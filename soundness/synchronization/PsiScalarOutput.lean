import PsiSavedOutput

namespace Omega.Synchronization.Compiler.ScalarOutput
open SavedOutput

-- Decoder correspondence remains a trust boundary: one immutable artifact,
-- its full declaration roster and synchronization scan, all blocks in order,
-- typed operands, direct-call linking, frame reads and exact body ends.
-- A target-compacted roster alone cannot witness the full catalog.
structure Op where
  kind : Nat
  u64 : Bool := false
  constant : UInt64 := 0

structure Body where
  id : Nat
  ok : Bool
  writeTag : Option Nat
  writeCount : Option Nat
  blocks : List (List Op)
  parameters : Nat := 0
  returnsWord : Bool := false

-- read_operations threads the accumulator through every block. Kind 91
-- covers both trapping shifts, independently of the decoded primitive.
def scan (ops : List Op) (seen : Bool) : Bool :=
  ops.foldl (fun acc op => acc || op.kind == 91) seen

theorem scan_exact (ops : List Op) (seen : Bool) :
    scan ops seen = false ↔ seen = false ∧ ∀ op ∈ ops, op.kind ≠ 91 := by
  induction ops generalizing seen with
  | nil => simp [scan]
  | cons op ops ih =>
    change scan ops (seen || op.kind == 91) = false ↔ _
    simp [ih, and_assoc]

-- published_writes accepts an absent frame for decoding. Only a present
-- tag followed by a successful zero count establishes an empty frame.
def Body.emptyFrame (b : Body) := b.writeTag == some 1 && b.writeCount == some 0

def Body.supports (b : Body) :=
  b.ok && b.emptyFrame && !scan b.blocks.flatten false

-- scalar_inspection.check_calls separately limits executable operations
-- to scalar leaves (including wrapping shifts 17 and 18) and direct calls.
def allowed (k : Nat) := 1 ≤ k ∧ k ≤ 20 ∨ k = 33 ∨ k = 34
instance (k : Nat) : Decidable (allowed k) := by unfold allowed; infer_instance

def Body.checked (b : Body) :=
  b.supports && b.blocks.flatten.all fun op => decide (allowed op.kind)

def project (op : Op) : Operation :=
  if ¬ allowed op.kind then .unsupported op.kind
  else if op.u64 then
    match op.kind with
    | 1 => .word (.const op.constant)
    | 3 => .word .add
    | 5 => .word .sub
    | 7 => .word .mul
    | _ => .nativeScalar
  else .nativeScalar

structure Module where
  declared : List Nat
  bodies : List Body
  entry : Option Nat
  complete : Bool
  slots : Bool
  globals : List Nat

def input (m : Module) (b : Body) : Input :=
  let others := m.bodies.filter (·.id != b.id)
  ⟨m.entry, m.complete, m.slots, m.globals,
   others.map (fun x => x.blocks.flatten.map (tag ∘ project) ++ [0]),
   b.parameters, b.blocks.map (List.map project), b.returnsWord⟩

-- Unfiltered route. The target-specific caller below first verifies the
-- complete synchronization catalog and then supplies the compact module.
def select (target : Target) (m : Module) : Option Input := do
  guard (m.bodies.map Body.id = m.declared ∧ m.declared.Nodup ∧ 0 ∉ m.declared)
  guard (m.bodies.all Body.checked)
  let id ← m.entry
  let root ← m.bodies.find? (·.id == id)
  SavedOutput.select target (input m root)

variable {target : Target} {m : Module} {b : Body} {q : Input}

theorem selected (ok : select target m = some q) :
    m.bodies.map Body.id = m.declared ∧
    (∀ x ∈ m.bodies, x.ok = true ∧ x.writeTag = some 1 ∧ x.writeCount = some 0 ∧
      ∀ op ∈ x.blocks.flatten, op.kind ≠ 91 ∧ allowed op.kind) ∧
    ∃ root ∈ m.bodies, m.entry = some root.id ∧ q = input m root ∧
      SavedOutput.select target (input m root) = some q := by
  simp only [select, guard, Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, roster, _, all, id, entry, root, found, chosen⟩ := ok
  split at roster <;> try contradiction
  next shape =>
    split at all <;> try contradiction
    next checked =>
      have name := List.find?_some found
      refine ⟨shape.1, ?_, root, List.mem_of_find?_eq_some found, ?_, (admitted chosen).1, chosen⟩
      · intro x mem
        have h := List.all_eq_true.mp checked x mem
        simp only [Body.checked, Body.supports, Body.emptyFrame, Bool.and_eq_true,
          beq_iff_eq, Bool.not_eq_true', scan_exact, List.all_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, fun op inBody =>
          ⟨h.1.2.2 op inBody, h.2 op inBody⟩⟩
      · rw [entry, eq_of_beq name]

theorem incomplete (missing : m.bodies.map Body.id ≠ m.declared) :
    select target m = none := by
  cases h : select target m with
  | none => rfl
  | some _ => exact (missing (selected h).1).elim

theorem bad_frame (mem : b ∈ m.bodies)
    (bad : b.ok ≠ true ∨ b.writeTag ≠ some 1 ∨ b.writeCount ≠ some 0) :
    select target m = none := by
  cases h : select target m with
  | none => rfl
  | some _ =>
    obtain ⟨valid, tag, count, _⟩ := (selected h).2.1 _ mem
    simp [valid, tag, count] at bad

-- The shift is rejected by the output guard itself, even before checking
-- the linked tag vocabulary. Later neutral operations cannot erase it.
theorem hidden_shift {block op} (mem : b ∈ m.bodies) (atBlock : block ∈ b.blocks)
    (inside : op ∈ block) (shift : op.kind = 91) :
    b.supports = false ∧ select target m = none := by
  have seen := List.mem_flatten.mpr ⟨block, atBlock, inside⟩
  have trapped : scan b.blocks.flatten false = true := by
    cases h : scan b.blocks.flatten false with
    | true => rfl
    | false => exact (((scan_exact _ _).mp h).2 op seen shift).elim
  refine ⟨by simp [Body.supports, trapped], ?_⟩
  cases h : select target m with
  | none => rfl
  | some _ => exact ((((selected h).2.1 _ mem).2.2.2 op seen).1 shift).elim

theorem unsupported {block op} (mem : b ∈ m.bodies) (atBlock : block ∈ b.blocks)
    (inside : op ∈ block) (bad : ¬ allowed op.kind) :
    select target m = none := by
  cases h : select target m with
  | none => rfl
  | some _ =>
    have seen := List.mem_flatten.mpr ⟨block, atBlock, inside⟩
    exact (bad (((selected h).2.1 _ mem).2.2.2 op seen).2).elim

theorem no_blocked (ok : select target m = some q) (blocked : Nat → Prop) :
    ¬ Compatibility.BlockWitness (rows q) blocked := by
  obtain ⟨_, _, _, _, chosen⟩ := (selected ok).2.2
  exact SavedOutput.no_blocked_group chosen blocked

private def unit : Body := ⟨1,true,some 1,some 0,[[]],0,false⟩
private def one : Module := ⟨[1],[unit],some 1,true,false,[]⟩
private def two (other : Body) : Module :=
  { one with declared := [1,2], bodies := [unit, {other with id := 2}] }
private def op (kind : Nat) : Op := {kind}

#guard (select .wasm32 one).isSome
#guard (select .wasm32 {one with bodies := [{unit with blocks := [[op 91]]}]}).isNone
#guard (select .wasm32 {one with bodies := [{unit with writeTag := some 0}]}).isNone
#guard (select .canonical (two unit)).isSome
#guard (select .native (two {unit with blocks := [[op 17],[op 18]]})).isSome
#guard (select .native (two {unit with blocks := [[op 1,op 91],[op 3]]})).isNone
#guard (select .canonical (two {unit with blocks := [[],[op 91,op 7]]})).isNone
#guard (select .native (two {unit with blocks := [[op 35]]})).isNone
#guard (select .native (two {unit with blocks := [[op 0]]})).isNone
#guard (select .native (two {unit with writeTag := some 0})).isNone
#guard (select .native (two {unit with writeTag := none})).isNone
#guard (select .native (two {unit with writeTag := some 2})).isNone
#guard (select .native (two {unit with writeCount := none})).isNone
#guard (select .native (two {unit with writeCount := some 1})).isNone
#guard (select .native (two {unit with ok := false})).isNone
#guard (select .native {one with declared := [1,2]}).isNone
#guard (select .native {one with complete := false}).isNone
#guard (select .native {one with globals := [76]}).isNone
#guard (select .native {one with slots := true}).isNone
#guard (select .native {one with entry := some 2}).isNone

#print axioms scan_exact
#print axioms selected
#print axioms incomplete
#print axioms bad_frame
#print axioms hidden_shift
#print axioms unsupported
#print axioms no_blocked


-- The target route filters a declaration graph, never the input to the
-- synchronization scan. Model a visited set, without depending on the
-- traversal order or minimality of the closure. The decoder must still
-- supply the complete effects, calls, evidence ownership and scalar bodies
-- of the same artifact. Omitted machines need no scalar representation.
structure Machine where
  id : Nat
  effects : List Nat
  calls : List Nat := []
  sealed : Bool := false

structure Catalog where
  count : Nat
  machines : List Machine
  seen : Nat → Bool

def Catalog.roster (c : Catalog) := c.machines.map Machine.id

def Catalog.kept (c : Catalog) := c.roster.filter c.seen

def Catalog.rows (c : Catalog) (m : Module) :=
  m.globals ++ c.machines.flatMap Machine.effects

-- The packed scalar module carries the original wire IDs. Its entry is
-- checked by select. Every retained callee must be in that same module.
def Catalog.valid (c : Catalog) (m : Module) : Bool :=
  decide (c.roster = List.range' 1 c.count ∧ m.declared = c.kept) &&
    (c.machines.all fun r => !c.seen r.id ||
      (!r.sealed && r.calls.all (fun id => m.declared.contains id))) &&
    Mandatory.selfHost m.complete m.slots (c.rows m)

def admit (c : Catalog) (m : Module) : Option Input :=
  if c.valid m then select .canonical m else none

variable {c : Catalog} {r : Machine}

theorem compact_ok (ok : admit c m = some q) :
    c.roster = List.range' 1 c.count ∧ m.declared = c.kept ∧
    (∀ x ∈ c.machines, c.seen x.id = true →
      x.sealed = false ∧ ∀ id ∈ x.calls, id ∈ m.declared) ∧
    Mandatory.selfHost m.complete m.slots (c.rows m) = true ∧
    select .canonical m = some q := by
  unfold admit at ok
  split at ok
  next checked =>
    simp only [Catalog.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
    refine ⟨checked.1.1.1, checked.1.1.2, ?_, checked.2, ok⟩
    intro x member kept
    simpa [kept] using checked.1.2 x member
  · contradiction

-- In particular, an entry originally numbered 3 cannot become 2 after
-- removing the body at slot 2. Ranks are relative to the full catalog.
theorem ranked (ok : admit c m = some q) :
    m.bodies.map Body.id = c.roster.filter c.seen ∧
    (m.bodies.map Body.id).Sublist c.roster ∧
    m.bodies.Pairwise (fun x y => x.id < y.id) ∧
    ∀ b ∈ m.bodies, b.id ∈ c.roster ∧ c.seen b.id = true := by
  obtain ⟨full, kept, _, _, chosen⟩ := compact_ok ok
  have ids : m.bodies.map Body.id = c.roster.filter c.seen := (selected chosen).1.trans kept
  refine ⟨ids, by rw [ids]; exact List.filter_sublist, ?_, ?_⟩
  · apply (List.pairwise_map (f := Body.id) (R := fun a b => a < b)).mp
    rw [ids, full]
    exact List.Pairwise.filter _ (List.pairwise_lt_range' 1)
  · intro x mem
    have h := List.mem_map_of_mem (f := Body.id) mem
    rw [ids] at h
    exact List.mem_filter.mp h

theorem kept_entry (ok : admit c m = some q) :
    ∃ root ∈ m.bodies, m.entry = some root.id ∧ q.entry = some root.id ∧
      root.id ∈ c.roster ∧ c.seen root.id = true := by
  obtain ⟨root, member, entry, same, _⟩ := (selected (compact_ok ok).2.2.2.2).2.2
  refine ⟨root, member, entry, ?_, (ranked ok).2.2.2 _ member⟩
  rw [same]
  exact entry

theorem retained (ok : admit c m = some q) (member : r ∈ c.machines)
    (kept : c.seen r.id = true) :
    r.sealed = false ∧ (∀ id ∈ r.calls, id ∈ m.bodies.map Body.id) ∧
    ∃ b ∈ m.bodies, b.id = r.id ∧ b.ok = true ∧
      b.writeTag = some 1 ∧ b.writeCount = some 0 ∧
      ∀ op ∈ b.blocks.flatten, op.kind ≠ 91 ∧ allowed op.kind := by
  obtain ⟨_, _, closure, _, chosen⟩ := compact_ok ok
  obtain ⟨unsealed, edges⟩ := closure r member kept
  refine ⟨unsealed, by rw [(selected chosen).1]; exact edges, ?_⟩
  have present : r.id ∈ m.bodies.map Body.id := by
    rw [(ranked ok).1]
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem member, kept⟩
  obtain ⟨body, mem, eq⟩ := List.mem_map.mp present
  exact ⟨body, mem, eq, (selected chosen).2.1 body mem⟩

-- No membership in the compacted set is required for this rejection.
theorem dormant {t : Nat} (member : r ∈ c.machines)
    (occurs : t ∈ r.effects) (effect : t ≠ 0) : admit c m = none := by
  cases h : admit c m with
  | none => rfl
  | some _ =>
    have all := (Mandatory.neutral_iff.mp (compact_ok h).2.2.2.1).2.2
    have mem : t ∈ c.rows m :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, member, occurs⟩)
    exact (effect ((Compatibility.absence_iff.mp all).2.2 t mem)).elim

theorem both_safe (ok : admit c m = some q) (blocked : Nat → Prop) :
    ¬ Compatibility.BlockWitness (c.rows m) blocked ∧
    ¬ Compatibility.BlockWitness (SavedOutput.rows q) blocked :=
  ⟨Mandatory.no_blocked_group (compact_ok ok).2.2.2.1 blocked,
   no_blocked (compact_ok ok).2.2.2.2 blocked⟩

private def whole : Catalog :=
  ⟨3, [⟨1,[0],[],false⟩, ⟨2,[0],[],true⟩, ⟨3,[0],[1],false⟩], (· != 2)⟩
private def packed : Module :=
  {one with declared := [1,3], bodies := [unit, {unit with id := 3, blocks := [[op 34]]}], entry := some 3}

#guard (admit whole packed).isSome
#guard (admit {whole with count := 2} packed).isNone
#guard (admit {whole with machines := whole.machines.eraseIdx 1} packed).isNone
#guard (admit {whole with machines := whole.machines.set 1 ⟨1,[0],[],true⟩} packed).isNone
#guard (admit {whole with machines := whole.machines.reverse} packed).isNone
#guard (admit {whole with machines := whole.machines.set 1 ⟨2,[0,76],[],false⟩} packed).isNone
#guard (admit {whole with machines := whole.machines.set 2 ⟨3,[0],[2],false⟩} packed).isNone
#guard (admit {whole with machines := whole.machines.set 2 ⟨3,[0],[],true⟩} packed).isNone
#guard (admit whole {packed with bodies := packed.bodies.reverse}).isNone
#guard (admit whole {packed with entry := some 2}).isNone
#guard (admit whole {packed with declared := [1,2]}).isNone
#guard (admit whole {packed with globals := [76]}).isNone
#guard (admit whole {packed with slots := true}).isNone
#guard (admit whole {packed with complete := false}).isNone
#guard (admit whole {packed with bodies := [{unit with writeTag := none}, {unit with id := 3}]}).isNone
#guard (admit whole {packed with bodies := [{unit with blocks := [[op 91]]}, {unit with id := 3}]}).isNone

#print axioms compact_ok
#print axioms ranked
#print axioms kept_entry
#print axioms retained
#print axioms dormant
#print axioms both_safe

-- The canonical reader alone can carry an operation-level Trap site.
-- Keep the original output theorem for read_program. The extra branch
-- records crash coverage, without turning a shift into a wrapping opcode.
def Op.isShift (x : Op) : Bool :=
  x.kind == 91 && (x.constant == 6 || x.constant == 7)

def inspectBody (native trap : Bool) (b : Body) : Bool :=
  let seen := scan b.blocks.flatten false
  b.ok && (b.supports || (native && seen && !b.emptyFrame && trap)) &&
    b.blocks.flatten.all fun x => decide (allowed x.kind) || (seen && x.isShift)

theorem strict_body (b : Body) (trap : Bool) :
    inspectBody false trap b = b.checked := by
  cases found : scan b.blocks.flatten false <;>
    simp [inspectBody, Body.checked, Body.supports, found, Bool.and_assoc]

theorem native_shift {x : Op} {native trap : Bool}
    (ok : inspectBody native trap b = true) (mem : x ∈ b.blocks.flatten)
    (tag : x.kind = 91) :
    native = true ∧ trap = true ∧ b.ok = true ∧ b.emptyFrame = false ∧
    (x.constant = 6 ∨ x.constant = 7) := by
  have found : scan b.blocks.flatten false = true := by
    cases h : scan b.blocks.flatten false with
    | true => rfl
    | false => exact (((scan_exact _ _).mp h).2 x mem tag).elim
  simp only [inspectBody, Body.supports, found, Bool.not_true, Bool.and_false,
    Bool.false_or, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
  have valid := ok.2 x mem
  have bad : ¬ allowed 91 := by decide
  simp [bad, Op.isShift, tag] at valid
  exact ⟨ok.1.2.1.1, ok.1.2.2, ok.1.1, ok.1.2.1.2, valid⟩

-- This is the input obligation, before translation or target-specific
-- refusals. The crash bit is indexed by original machine ID.
def inspected (native : Bool) (trap : Nat → Bool) (c : Catalog) (m : Module) : Bool :=
  c.valid m && (m.bodies.map Body.id == m.declared) &&
    m.bodies.any (fun x => m.entry == some x.id) &&
    m.bodies.all (fun x => inspectBody native (trap x.id) x)

variable {native : Bool} {trap : Nat → Bool}

theorem inspection (ok : inspected native trap c m = true) :
    c.roster = List.range' 1 c.count ∧ m.bodies.map Body.id = c.kept ∧
    (∃ x ∈ m.bodies, m.entry = some x.id ∧ x.id ∈ c.roster ∧ c.seen x.id = true) ∧
    (∀ x ∈ c.machines, c.seen x.id = true →
      x.sealed = false ∧ ∀ id ∈ x.calls, id ∈ m.bodies.map Body.id) ∧
    Mandatory.selfHost m.complete m.slots (c.rows m) = true ∧
    ∀ x ∈ m.bodies, inspectBody native (trap x.id) x = true := by
  simp only [inspected, Catalog.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨full,kept⟩,edges⟩,screen⟩,ids⟩,⟨x,mem,root⟩⟩,checked⟩ := ok
  have eq := ids.trans kept
  have member : x.id ∈ c.kept := by rw [← eq]; exact List.mem_map_of_mem mem
  refine ⟨full,eq,⟨x,mem,root,List.mem_filter.mp member⟩,?_,screen,checked⟩
  intro r hr seen
  rw [ids]
  simpa [seen] using edges r hr

def retainedRows (c : Catalog) (m : Module) :=
  m.globals ++ (c.machines.filter (fun x => c.seen x.id)).flatMap Machine.effects

theorem inspected_safe (ok : inspected native trap c m = true) (blocked : Nat → Prop) :
    ¬ Compatibility.BlockWitness (c.rows m) blocked ∧
    ¬ Compatibility.BlockWitness (retainedRows c m) blocked := by
  have safe := Mandatory.no_blocked_group (inspection ok).2.2.2.2.1 blocked
  refine ⟨safe, ?_⟩
  rintro ⟨worker,t,wait,mem,bad⟩
  apply safe
  refine ⟨worker,t,wait,?_,bad⟩
  rcases List.mem_append.mp mem with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨r,inside,has⟩ := List.mem_flatMap.mp h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp inside).1,has⟩)

private def shifted (n : UInt64) : Module :=
  {packed with bodies := [{unit with writeTag := some 0, writeCount := none, blocks := [[{kind := 91,constant := n}], [op 1]]}, {unit with id := 3, blocks := [[op 34]]}]}

#guard inspected true (· == 1) whole (shifted 6)
#guard inspected true (· == 1) whole (shifted 7)
#guard !inspected true (· == 1) whole (shifted 5)
#guard !inspected false (· == 1) whole (shifted 6)
#guard !inspected true (· == 3) whole (shifted 6)
#guard !inspected true (· == 1) {whole with machines := whole.machines.set 1 ⟨2,[76],[],true⟩} (shifted 6)
#guard !inspected true (· == 1) whole {(shifted 6) with slots := true}
#guard !inspected true (· == 1) whole {(shifted 6) with entry := some 2}

#print axioms strict_body
#print axioms native_shift
#print axioms inspection
#print axioms inspected_safe

-- The native reader now preserves predicates on Crash exits. Keep this
-- evidence separate from the synchronization rows and from shift sites.
-- Decoding must supply all sites, visible Boolean types, producer records
-- and the incoming edges of the same body. A merge, a same-target branch
-- or a missing predecessor supplies no usable fact.
abbrev Fact := Nat × Bool
abbrev Producer := Nat → Option (Nat × Bool)

def normalize (producer : Producer) (f : Fact) : Fact :=
  match producer f.1 with
  | none => f
  | some (x, literal) => (x, f.2 == literal)

-- A producer records exactly one equality against a Boolean literal,
-- with the operands already oriented by the reader.
def Consistent (p : Producer) (v : Nat → Bool) : Prop :=
  ∀ id x lit, p id = some (x, lit) → v id = (v x == lit)

def Holds (v : Nat → Bool) (f : Fact) := v f.1 = f.2

private theorem normalized {p : Producer} {v : Nat → Bool}
    (ok : Consistent p v) (f : Fact) : Holds v (normalize p f) ↔ Holds v f := by
  obtain ⟨i,b⟩ := f
  simp only [normalize, Holds]
  split
  · rfl
  · rename_i x l eq
    rw [ok i x l eq]
    cases l <;> cases b <;> cases v x <;> simp

inductive Incoming
  | jump (source : Nat)
  | branch (fact : Fact)
  | unknown

structure Flow where
  entry : Nat
  incoming : Nat → Incoming
  producer : Producer

-- Valuation on the final jump segment. Only the last distinct branch
-- establishes a fact. The entry and ambiguous arrivals give no evidence.
inductive Arrival (g : Flow) (v : Nat → Bool) : Nat → Prop
  | entry : Arrival g v g.entry
  | unknown {i} : g.incoming i = .unknown → Arrival g v i
  | jump {i j} : g.incoming i = .jump j → Arrival g v j → Arrival g v i
  | branch {i f} : g.incoming i = .branch f → Holds v f → Arrival g v i

def branchFact (g : Flow) (i : Nat) : Nat → Option Fact
  | 0 => none
  | n+1 =>
    if i = g.entry then none else
    match g.incoming i with
    | .jump j => branchFact g j n
    | .branch f => some f
    | .unknown => none

variable {g : Flow} {i n : Nat} {v : Nat → Bool} {f : Fact}

theorem branch_ok (arr : Arrival g v i) (found : branchFact g i n = some f) :
    Holds v f := by
  induction arr generalizing n with
  | entry => cases n <;> simp [branchFact] at found
  | unknown eq => cases n <;> simp [branchFact, eq] at found
  | jump eq _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp [branchFact, eq] at found
      exact ih found.2
  | branch eq h =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp [branchFact, eq] at found
      exact found.2 ▸ h

structure CrashSite where
  block : Nat
  edge : Nat
  cause : Nat
  frontierCount : Nat
  assembly : Bool
  guards : List Fact

structure Evidence where
  flow : Flow
  fuel : Nat
  visible : Nat → Nat → Bool
  abort : Bool
  sites : List CrashSite

def verifySite (native trap : Bool) (e : Evidence) (s : CrashSite) : Bool :=
  s.edge != 0 && ((s.cause == 1 && trap) || (s.cause == 2 && e.abort)) &&
    s.frontierCount == 0 && !s.assembly && decide (s.guards.length ≤ 2) &&
    (s.guards.isEmpty || (native &&
      match branchFact e.flow s.block e.fuel with
      | none => false
      | some b =>
        b.1 != 0 && (normalize e.flow.producer b).1 != 0 &&
          s.guards.all fun claim => claim.1 != 0 && e.visible s.block claim.1 &&
            decide (normalize e.flow.producer b = normalize e.flow.producer claim)))

variable {e : Evidence} {s : CrashSite} {hasTrap : Bool}

theorem site_ok (ok : verifySite native hasTrap e s = true) (mem : f ∈ s.guards) :
    native = true ∧ s.guards.length ≤ 2 ∧ e.visible s.block f.1 = true ∧
    ∀ valuation, Consistent e.flow.producer valuation →
      Arrival e.flow valuation s.block → Holds valuation f := by
  have nonempty : s.guards ≠ [] := by intro h; simp [h] at mem
  simp [verifySite, nonempty] at ok
  obtain ⟨⟨_,bound⟩,mode,valid⟩ := ok
  split at valid
  · contradiction
  · rename_i b found
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨_,visible⟩,same⟩ := valid.2 f mem
    refine ⟨mode,bound,visible,?_⟩
    intro valuation consistent arrival
    apply (normalized consistent f).mp
    rw [← same]
    exact (normalized consistent b).mpr (branch_ok arrival found)

-- Guard evidence can only restrict inspection. Even native guarded
-- sites cannot exempt a dormant row, remove a callee or replace a root.
def guarded (native : Bool) (trap : Nat → Bool) (evidence : Nat → Evidence)
    (c : Catalog) (m : Module) : Bool :=
  inspected native trap c m && m.bodies.all fun body =>
    let ev := evidence body.id
    ev.sites.all (verifySite native (trap body.id) ev)

variable {evidence : Nat → Evidence}

theorem guarded_safe (ok : guarded native trap evidence c m = true) (blocked : Nat → Prop) :
    inspected native trap c m = true ∧
    ¬ Compatibility.BlockWitness (c.rows m) blocked ∧
    ¬ Compatibility.BlockWitness (retainedRows c m) blocked := by
  have base := (Bool.and_eq_true _ _).mp ok |>.1
  exact ⟨base, inspected_safe base blocked⟩

theorem claim_ok (ok : guarded native trap evidence c m = true) (body : b ∈ m.bodies)
    (site : s ∈ (evidence b.id).sites) (mem : f ∈ s.guards) :
    native = true ∧ s.guards.length ≤ 2 ∧ (evidence b.id).visible s.block f.1 = true ∧
    ∀ valuation, Consistent (evidence b.id).flow.producer valuation →
      Arrival (evidence b.id).flow valuation s.block → Holds valuation f := by
  simp only [guarded, Bool.and_eq_true, List.all_eq_true] at ok
  exact site_ok (ok.2 b body s site) mem

private def route : Flow :=
  ⟨1, fun j => if j == 3 then .jump 2 else if j == 2 then .branch (5,false) else .unknown,
   fun id => if id == 7 then some (5,false) else none⟩

private def site : CrashSite := ⟨3,5,1,0,false,[(5,false),(7,true)]⟩
private def ev : Evidence := ⟨route,4,fun _ id => id == 5 || id == 7,false,[site]⟩

#guard verifySite true true ev site
#guard !verifySite false true ev site
#guard verifySite false true ev {site with guards := []}
#guard !verifySite true true ev {site with cause := 2}
#guard !verifySite true false ev site
#guard !verifySite true true ev {site with guards := [(5,false),(7,false)]}
#guard !verifySite true true ev {site with guards := [(5,false),(7,true),(7,true)]}
#guard !verifySite true true ev {site with frontierCount := 1}
#guard !verifySite true true ev {site with assembly := true}
#guard !verifySite true true {ev with flow := {route with entry := 2}} site
#guard !verifySite true true {ev with flow := {route with incoming := fun _ => .unknown}} site
#guard !verifySite true true {ev with fuel := 1} site
#guard !verifySite true true {ev with visible := fun _ id => id == 5} site

private def evidenceAt (id : Nat) : Evidence :=
  if id == 1 then ev else {ev with sites := []}

#guard guarded true (· == 1) evidenceAt whole (shifted 6)
#guard !guarded true (· == 1) evidenceAt
  {whole with machines := whole.machines.set 1 ⟨2,[76],[],true⟩} (shifted 6)
#guard !guarded true (· == 1) evidenceAt whole {(shifted 6) with entry := some 2}
#guard !guarded true (· == 1) evidenceAt
  {whole with machines := whole.machines.set 0 ⟨1,[],[2],false⟩} (shifted 6)

#print axioms claim_ok
#print axioms branch_ok
#print axioms site_ok
#print axioms guarded_safe

end Omega.Synchronization.Compiler.ScalarOutput
