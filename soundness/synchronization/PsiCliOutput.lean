import PsiScalarOutput

namespace Omega.Synchronization.Compiler.CliOutput
open ScalarOutput

-- The canonical publisher restricts borrowed byte views to these two
-- access/multiplicity pairs. Check the actual shape, carrier and access
-- bytes. There is no capacity word on this variant. Leave the next field
-- untouched, even if its first byte also looks like an access tag.
inductive View where
  | shared
  | mutableBorrow
  deriving DecidableEq

def encodeView (v : View) : List UInt8 :=
  [4, 1, match v with | .shared => 2 | .mutableBorrow => 3]

def readView : List UInt8 → Option (View × List UInt8)
  | 4 :: 1 :: 2 :: rest => some (.shared, rest)
  | 4 :: 1 :: 3 :: rest => some (.mutableBorrow, rest)
  | _ => none

theorem view_exact (bytes rest : List UInt8) (v : View) :
    readView bytes = some (v, rest) ↔ bytes = encodeView v ++ rest := by
  constructor
  · intro h
    unfold readView at h
    split at h <;> cases v <;> simp_all [encodeView]
  · rintro rfl
    cases v <;> rfl

-- In the freestanding writer the longest return sequence uses five
-- consecutive slots. The guard against a short buffer matters because
-- subtraction on the bound alone could admit count = 0.
theorem return_room {index count capacity : Nat} (idx : index ≤ count)
    (room : 5 ≤ capacity) (fits : count ≤ capacity - 5) :
    ∀ offset < 5, index + offset < capacity := by
  omega

#guard readView [4, 1, 2, 3] == some (.shared, [3])
#guard (readView [4, 1]).isNone
#guard (readView [4, 2, 2]).isNone
#guard (readView [4, 1, 4]).isNone

#print axioms view_exact
#print axioms return_room

-- Review the hosted revision separately from the historical shift-only
-- reader. As in ScalarOutput, constant on tag 91 is the wire primitive.
-- The decoder must supply every block, the per-operation obligation IDs
-- (including zeros), the crash mask and the full, pre-selection catalog.
structure Evidence where
  obligations : List (List Nat)
  trap : Bool

def binaries : List Nat := [1, 2, 3, 4, 5, 6, 7]
def structural : List Nat := [66, 107, 112, 115, 147, 151]

def supported (op : Op) : Bool :=
  decide (allowed op.kind) || (op.kind == 91 && binaries.contains op.constant.toNat)

-- Equality with the zero matrix also checks block boundaries. Reject local
-- record operations and other extensions outside this scalar subprofile.
def readBody (native : Bool) (ev : Evidence) (b : Body) : Bool :=
  let traps := scan b.blocks.flatten false
  (ev.obligations == b.blocks.map (List.map (fun _ => 0))) &&
    b.ok && ((b.emptyFrame && !traps) || (native && traps && !b.emptyFrame && ev.trap)) &&
    b.blocks.flatten.all supported

variable {b : Body} {op : Op} {native : Bool} {ev : Evidence}

theorem complete (ok : readBody native ev b = true) :
    ev.obligations = b.blocks.map (List.map (fun _ => 0)) ∧
    b.ok = true ∧ ∀ x ∈ b.blocks.flatten, allowed x.kind ∨
      (x.kind = 91 ∧ x.constant.toNat ∈ binaries) := by
  simp only [readBody, supported, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.2⟩

theorem trap_only (ok : readBody native ev b = true)
    (mem : op ∈ b.blocks.flatten) (tag : op.kind = 91) :
    native = true ∧ b.emptyFrame = false ∧ ev.trap = true ∧ op.constant.toNat ∈ binaries := by
  have h := (complete ok).2.2 op mem
  have bad : ¬ allowed 91 := by decide
  rw [tag] at h
  have seen : scan b.blocks.flatten false = true := by
    cases eq : scan b.blocks.flatten false with
    | true => rfl
    | false => exact ((scan_exact _ _ |>.mp eq).2 op mem tag).elim
  simp [readBody, seen] at ok
  exact ⟨ok.1.2.1.1, ok.1.2.1.2, ok.1.2.2, (h.resolve_left bad).2⟩

theorem non_scalar (ok : readBody native ev b = true)
    (mem : op ∈ b.blocks.flatten) : op.kind ∉ structural := by
  have h := (complete ok).2.2 op mem
  simp [structural, allowed] at h ⊢
  omega

theorem ordinary_body (ok : readBody false ev b = true) : b.checked = true := by
  have tags := (complete ok).2.2
  simp [readBody] at ok
  simp only [Body.checked, Body.supports, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨ok.1.1.2, ok.1.2.1⟩, ok.1.2.2⟩, ?_⟩
  intro x mem
  exact (tags x mem).resolve_right fun h => (scan_exact _ _ |>.mp ok.1.2.2).2 x mem h.1

-- Only the body predicate changes between readers. In particular a Trap
-- route cannot move the synchronization scan after target compaction.
def inspect (native : Bool) (evidence : Nat → Evidence) (c : Catalog) (m : Module) :=
  c.valid m && (m.bodies.map Body.id == m.declared) &&
    m.bodies.any (fun x => m.entry == some x.id) &&
    m.bodies.all (fun x => readBody native (evidence x.id) x)

variable {c : Catalog} {m : Module} {evidence : Nat → Evidence}

theorem ordinary (ok : inspect false evidence c m = true) :
    inspected false (fun _ => false) c m = true := by
  simp only [inspect, Bool.and_eq_true, List.all_eq_true] at ok
  simp only [inspected, Bool.and_eq_true, List.all_eq_true, strict_body]
  exact ⟨ok.1, fun x mem => ordinary_body (ok.2 x mem)⟩

theorem both_readers (ok : inspect native evidence c m = true) (blocked : Nat → Prop) :
    ¬ Compatibility.BlockWitness (c.rows m) blocked ∧
    ¬ Compatibility.BlockWitness (retainedRows c m) blocked := by
  simp only [inspect, Catalog.valid, Bool.and_eq_true] at ok
  have safe := Mandatory.no_blocked_group ok.1.1.1.2 blocked
  refine ⟨safe, ?_⟩
  rintro ⟨worker,t,wait,mem,bad⟩
  apply safe
  refine ⟨worker,t,wait,?_,bad⟩
  rcases List.mem_append.mp mem with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨r,inside,has⟩ := List.mem_flatMap.mp h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp inside).1,has⟩)

-- Only strict inputs may go on to the existing output selector. Native
-- inspection alone does not validate any target bytes or authorize a run.
def output (target : SavedOutput.Target) (evs : Nat → Evidence) (cat : Catalog) (mod : Module) :=
  if inspect false evs cat mod then ScalarOutput.select target mod else none

theorem output_safe {target : SavedOutput.Target} {q : SavedOutput.Input}
    (ok : output target evidence c m = some q) (blocked : Nat → Prop) :
    inspected false (fun _ => false) c m = true ∧
    ScalarOutput.select target m = some q ∧
    ¬ Compatibility.BlockWitness (c.rows m) blocked ∧
    ¬ Compatibility.BlockWitness (retainedRows c m) blocked ∧
    ¬ Compatibility.BlockWitness (SavedOutput.rows q) blocked := by
  unfold output at ok
  split at ok
  · rename_i read
    obtain ⟨full, kept⟩ := both_readers read blocked
    exact ⟨ordinary read, ok, full, kept, ScalarOutput.no_blocked ok blocked⟩
  · contradiction

private def body (n : UInt64) : Body :=
  ⟨1, true, some 0, none, [[{kind := 1}], [{kind := 91, constant := n}]], 0, false⟩
private def evidenceForTrap : Evidence := ⟨[[0],[0]], true⟩
private def catalog : Catalog := ⟨2, [⟨1,[0],[],false⟩, ⟨2,[0],[],true⟩], (· == 1)⟩
private def sample : Module := ⟨[1], [body 1], some 1, true, false, []⟩
private def clean : Body :=
  {body 1 with writeTag := some 1, writeCount := some 0, blocks := [[{kind := 1}], [{kind := 3}]]}

#guard binaries.all (fun n => readBody true evidenceForTrap (body n.toUInt64))
#guard !readBody true evidenceForTrap (body 0)
#guard !readBody true evidenceForTrap (body 8)
#guard !readBody false evidenceForTrap (body 1)
#guard !readBody true ⟨[[0],[0]], false⟩ (body 1)
#guard !readBody true ⟨[[0],[1]], true⟩ (body 1)
#guard !readBody false ⟨[[0,0]], false⟩ clean
#guard inspect false (fun _ => evidenceForTrap) catalog {sample with bodies := [clean]}
#guard inspect true (fun _ => evidenceForTrap) catalog sample
#guard !inspect true (fun _ => evidenceForTrap)
  {catalog with machines := catalog.machines.set 1 ⟨2,[76],[],true⟩} sample

#print axioms complete
#print axioms trap_only
#print axioms non_scalar
#print axioms ordinary_body
#print axioms ordinary
#print axioms both_readers
#print axioms output_safe
end Omega.Synchronization.Compiler.CliOutput
