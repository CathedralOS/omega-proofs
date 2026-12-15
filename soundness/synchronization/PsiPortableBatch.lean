import PsiSavedOutput

namespace Omega.Synchronization.Compiler.PortableBatch
open SavedOutput

-- Products on the self-host --emit-psi path may share an output path.
-- A decoder is fixed across all requests. Decoding and the checked target
-- lookup are parameters until the wire extraction itself has been proved.
abbrev Bytes := List UInt8

structure Product where
  target : String
  entry : Nat
  fingerprint : Bytes
  image : Bytes

structure Catalog where
  input : Input
  fingerprint : Bytes
  manifest : Bytes
  contract : String → Option Nat

abbrev Reader := Bytes → Option Catalog

structure File where
  bytes : Bytes
  manifest : Bytes
  deriving DecidableEq

def verify (read : Reader) (p : Product) : Option File := do
  let catalog ← read p.image
  let _ ← decode catalog.input
  if p.entry ≠ 0 ∧ catalog.input.entry = some p.entry ∧
    catalog.contract p.target = some p.entry ∧ catalog.fingerprint = p.fingerprint then
    some ⟨p.image, catalog.manifest⟩
  else none

-- Latch disagreement, even if a later target agrees with the first.
def compareRest (read : Reader) (first : File) : List Product → Bool → Option File
  | [], disagree => if disagree then none else some first
  | next :: rest, disagree => do
    let f ← verify read next
    compareRest read first rest (disagree || decide (f ≠ first))

-- The caller supplies the actual workspace bound. For an unlimited
-- request the quota can equal that bound. Neither one establishes identity.
def publish (read : Reader) (capacity quota : Nat) : List Product → Option File
  | [] => none
  | first :: rest => do
    let f ← verify read first
    if 0 < f.bytes.length ∧ f.bytes.length ≤ capacity ∧ f.bytes.length ≤ quota then
      compareRest read f rest false
    else none

variable {read : Reader} {first out : File} {xs : List Product} {capacity quota : Nat}

private theorem compare_exact {flag : Bool} :
    compareRest read first xs flag = some out ↔
      flag = false ∧ first = out ∧ ∀ p ∈ xs, verify read p = some out := by
  induction xs generalizing flag with
  | nil => cases flag <;> simp [compareRest]
  | cons p ps ih =>
    cases h : verify read p with
    | none => simp [compareRest, h]
    | some f =>
      simp [compareRest, h, ih]
      grind

theorem batch_exact :
    publish read capacity quota xs = some out ↔
    xs ≠ [] ∧ 0 < out.bytes.length ∧ out.bytes.length ≤ capacity ∧
    out.bytes.length ≤ quota ∧ ∀ p ∈ xs, verify read p = some out := by
  cases xs with
  | nil => simp [publish]
  | cons p ps =>
    cases h : verify read p with
    | none => simp [publish, h]
    | some f =>
      simp [publish, h, compare_exact]
      grind

-- Every requested target is justified by a single decoded catalog
-- for the exact bytes published. Digest injectivity is unnecessary.
theorem same_catalog (ok : publish read capacity quota xs = some out) :
    ∃ c, read out.bytes = some c ∧ c.manifest = out.manifest ∧
      Mandatory.selfHost c.input.complete c.input.slots (rows c.input) = true ∧
      (∀ blocked, ¬ Compatibility.BlockWitness (rows c.input) blocked) ∧
      ∀ p ∈ xs, p.image = out.bytes ∧ p.entry ≠ 0 ∧
        c.input.entry = some p.entry ∧ c.contract p.target = some p.entry ∧
        c.fingerprint = p.fingerprint := by
  obtain ⟨nonempty, _, _, _, targets⟩ := batch_exact.mp ok
  have each : ∀ p ∈ xs, ∃ c, read out.bytes = some c ∧ c.manifest = out.manifest ∧
      Mandatory.selfHost c.input.complete c.input.slots (rows c.input) = true ∧
      p.image = out.bytes ∧ p.entry ≠ 0 ∧ c.input.entry = some p.entry ∧
      c.contract p.target = some p.entry ∧ c.fingerprint = p.fingerprint := by
    intro p mem
    have checked := targets p mem
    cases h : read p.image with
    | none => simp [verify, h] at checked
    | some c =>
      simp only [verify, h] at checked
      obtain ⟨accepted, emitted⟩ := any_driver _ checked
      split at emitted <;> simp at emitted
      subst out
      exact ⟨c, h, rfl, accepted, rfl, by assumption⟩
  obtain ⟨p, mem⟩ := List.exists_mem_of_ne_nil xs nonempty
  obtain ⟨c, h, manifest, admitted, _⟩ := each p mem
  refine ⟨c, h, manifest, admitted, Mandatory.no_blocked_group admitted, ?_⟩
  intro t member
  obtain ⟨d, hd, _, _, result⟩ := each t member
  cases Option.some.inj (hd.symm.trans h)
  exact result

private def sample : Product := ⟨"linux", 1, [2], [3]⟩
private def fixture : Reader := fun _ =>
  some ⟨⟨some 1, true, false, [], [], 0, [[]], false⟩, [2], [4],
    fun target => if target = "unknown" then none else some 1⟩

example : publish fixture 1 1 [sample, { sample with target := "mac" }] =
    some ⟨[3], [4]⟩ := by decide
example : publish fixture 1 1 [sample, { sample with image := [5] }, sample] = none := by decide
example : publish fixture 1 1 [sample, { sample with target := "unknown" }] = none := by decide
example : publish fixture 1 0 [sample] = none := by decide

example : publish fixture 0 1 [sample] = none := by decide

#print axioms batch_exact
#print axioms same_catalog
end Omega.Synchronization.Compiler.PortableBatch
