import PsiMandatory

namespace Omega.Synchronization.Compiler.SavedOutput

-- Model the input to instruction selection, after scalar decoding, entry
-- lookup and type checking. The decoder must faithfully supply the global
-- rows, every other body, and the scan status of this very artifact.
inductive Target where
  | native | canonical | wasm32

inductive Word where
  | const (value : UInt64)
  | add | sub | mul
  deriving DecidableEq

inductive Operation where
  | word (op : Word)
  | nativeScalar
  | unsupported (tag : Nat)

structure Input where
  entry : Option Nat
  complete : Bool
  slots : Bool
  globals : List Nat
  others : List (List Nat)
  parameters : Nat
  -- Every block is included, even when unreachable from the entry.
  blocks : List (List Operation)
  -- Scalar decoder admits a unit return or a typed result here.
  returnsWord : Bool

def Input.body (p : Input) := p.blocks.flatten

def tag : Operation → Nat
  | .unsupported t => t
  | _ => 0

-- The final neutral row is the scalar return. Never truncate the effect
-- projection to the selected entry, even on single-block lowering paths.
def rows (p : Input) : List Nat :=
  p.globals ++ p.others.flatten ++ p.body.map tag ++ [0]

def supported (target : Target) : Operation → Bool
  | .word _ => true
  | .nativeScalar => match target with
    | .native | .canonical => true
    | .wasm32 => false
  | .unsupported _ => false

-- The scalar decoder withholds the input on refusal. No output driver
-- receives a flag that it could ignore.
def decode (p : Input) : Option Input :=
  match p.entry with
  | none => none
  | some _ => if Mandatory.selfHost p.complete p.slots (rows p) then some p else none

-- Driver-specific restrictions can only reject more inputs.
def select (target : Target) (p : Input) : Option Input :=
  (decode p).bind fun checked =>
    if decide (checked.parameters = 0) &&
       (match target with
        | .native => decide (0 < checked.blocks.length ∧ checked.blocks.length ≤ 64)
        | .canonical => decide (0 < checked.blocks.length ∧ checked.blocks.length ≤ 16)
        | .wasm32 => decide (checked.blocks.length = 1) && checked.others.isEmpty) &&
       checked.body.all (supported target)
    then some checked else none

variable {target : Target} {p q : Input}

-- The admission implication is independent of the selected backend.
theorem any_driver {α : Type} (emit : Input → Option α) {image : α}
    (ok : (decode p).bind emit = some image) :
    Mandatory.selfHost p.complete p.slots (rows p) = true ∧ emit p = some image := by
  cases h : p.entry with
  | none => simp [decode, h] at ok
  | some id =>
    simp only [decode, h] at ok
    split at ok
    · exact ⟨by assumption, ok⟩
    · contradiction

theorem missing_entry {α : Type} (emit : Input → Option α) (h : p.entry = none) :
    (decode p).bind emit = none := by
  simp [decode, h]

theorem admitted (ok : select target p = some q) :
    q = p ∧ Mandatory.selfHost q.complete q.slots (rows q) = true ∧
    q.parameters = 0 ∧
    (match target with
     | .native => 0 < q.blocks.length ∧ q.blocks.length ≤ 64
     | .canonical => 0 < q.blocks.length ∧ q.blocks.length ≤ 16
     | .wasm32 => q.blocks.length = 1 ∧ q.others = []) ∧
    ∀ op ∈ q.body, supported target op = true := by
  unfold select at ok
  obtain ⟨checked, selected⟩ := any_driver _ ok
  cases target <;> simp [and_assoc] at selected ⊢ <;> grind

theorem no_escape {t : Nat} (occurs : t ∈ rows p) (bad : t ≠ 0) :
    select target p = none := by
  cases h : select target p with
  | none => rfl
  | some q =>
    obtain ⟨rfl, checked, _⟩ := admitted h
    have neutral := (Mandatory.neutral_iff.mp checked).2.2
    exact False.elim (bad ((Compatibility.absence_iff.mp neutral).2.2 t occurs))

theorem every_block {block : List Operation} {op : Operation}
    (ok : select target p = some q) (member : block ∈ q.blocks) (inside : op ∈ block) :
    supported target op = true :=
  (admitted ok).2.2.2.2 op (List.mem_flatten.mpr ⟨block, member, inside⟩)

theorem no_blocked_group (ok : select target p = some q) (blocked : Nat → Prop) :
    ¬ Compatibility.BlockWitness (rows q) blocked :=
  Mandatory.no_blocked_group (admitted ok).2.1 blocked

-- Instruction kind numbers in backend_wasm/atomics_and_memory64.omg,
-- before binary encoding. Keep unsupported inputs visible as missing
-- entries so the proof must account for every input operation.
def wasmKind : Operation → Option Nat
  | .word (.const _) => some 15
  | .word .add => some 26
  | .word .sub => some 27
  | .word .mul => some 41
  | _ => none

def wasmKinds (p : Input) : List (Option Nat) :=
  p.body.map wasmKind ++
    -- i64.const 0, i64.ne, if, unreachable, end or a unit return.
    if p.returnsWord then [some 15, some 22, some 1, some 0, some 4] else [some 6]

theorem wasm_closed (ok : select .wasm32 p = some q) :
    q.others = [] ∧ q.slots = false ∧
    (∀ op ∈ q.body, ∃ w, op = .word w) ∧
    ∀ k ∈ wasmKinds q, ∃ n, k = some n ∧ n ∈ [15, 26, 27, 41, 22, 1, 0, 4, 6] := by
  obtain ⟨_, checked, _, ⟨_, single⟩, allOps⟩ := admitted ok
  have typed : ∀ op ∈ q.body, ∃ w, op = .word w := by
    intro op member
    have accepted := allOps op member
    cases op <;> simp [supported] at accepted ⊢
  refine ⟨single, (Mandatory.neutral_iff.mp checked).2.1, typed, ?_⟩
  intro k member
  rcases List.mem_append.mp member with fromBody | fromExit
  · obtain ⟨op, occurs, rfl⟩ := List.mem_map.mp fromBody
    obtain ⟨w, rfl⟩ := typed _ occurs
    cases w <;> simp [wasmKind]
  · split at fromExit <;> simp at fromExit ⊢ <;> grind

-- Positive controls keep the profile inhabited. A dormant effect rules
-- out native admission even when the selected entry is an empty return.
private def unitInput : Input := ⟨some 1, true, false, [], [], 0, [[]], false⟩
example : select .native unitInput = some unitInput := by rfl
example : select .wasm32 unitInput = some unitInput := by rfl
example : select .native { unitInput with others := [[0, 76]] } = none := by rfl
example : select .wasm32 { unitInput with blocks := [[.nativeScalar]] } = none := by rfl

private def branchInput : Input := { unitInput with blocks := [[.nativeScalar], [], []] }
example : select .native branchInput = some branchInput := by rfl
example : select .canonical branchInput = some branchInput := by rfl
example : select .canonical { unitInput with blocks := [[], [.unsupported 0]] } = none := by rfl
example : select .wasm32 { unitInput with blocks := [[], []] } = none := by rfl

#print axioms missing_entry
#print axioms any_driver
#print axioms admitted
#print axioms every_block
#print axioms no_escape
#print axioms no_blocked_group
#print axioms wasm_closed
end Omega.Synchronization.Compiler.SavedOutput
