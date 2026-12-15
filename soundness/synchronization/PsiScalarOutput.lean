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

-- No live-set or entry filter precedes the body checks.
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

end Omega.Synchronization.Compiler.ScalarOutput
