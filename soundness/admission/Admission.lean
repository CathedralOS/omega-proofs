import Init

namespace Omega.Admission

-- A full key encodes the expected type, context, levels and ordered signature.
-- The caller supplies the key and the permitted ordinals in that signature.
abbrev Key := List UInt8

structure Request where
  source : String
  key : Key
  grants : List Nat

structure Observed where
  source : String
  key : Key
  closed : Bool
  kernelChecked : Bool
  uses : List Nat

private def listed (i : Nat) : List Nat → Bool
  | [] => false
  | j :: js => if i = j then true else listed i js

private theorem listed_mem {i : Nat} {xs : List Nat} (h : listed i xs = true) : i ∈ xs := by
  induction xs with
  | nil => cases h
  | cons j js ih =>
    by_cases eq : i = j
    · exact eq ▸ List.Mem.head _
    · unfold listed at h
      rw [ite_eq_right eq] at h
      exact List.Mem.tail _ (ih h)

def accept (r : Request) (c : Observed) : Bool :=
  decide (c.source = r.source) && decide (c.key = r.key) &&
    c.closed && c.kernelChecked && c.uses.all (fun i => listed i r.grants)

private theorem both {a b : Bool} (h : a && b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl, rfl⟩

private theorem each {α : Type} (test : α → Bool) {xs : List α}
    (h : xs.all test = true) : ∀ x ∈ xs, test x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons head tail ih =>
    obtain ⟨hh, ht⟩ := both h
    intro x hx
    cases hx with
    | head => exact hh
    | tail _ rest => exact ih ht x rest

theorem accepted (r : Request) (c : Observed) (h : accept r c = true) :
    (((c.source = r.source ∧ c.key = r.key) ∧ c.closed = true) ∧ c.kernelChecked = true) ∧
      ∀ i ∈ c.uses, i ∈ r.grants := by
  obtain ⟨checked, included⟩ := both h
  obtain ⟨closed, kernel⟩ := both checked
  obtain ⟨identities, noFree⟩ := both closed
  obtain ⟨source, key⟩ := both identities
  exact ⟨⟨⟨⟨of_decide_eq_true source, of_decide_eq_true key⟩, noFree⟩, kernel⟩,
    fun i hi => listed_mem (each _ included i hi)⟩

-- Interpretation of a grant depends on the full signature that names it.
structure Interpretation where
  goal : Key → Prop
  grant : Key → Nat → Prop

-- This is the explicit metatheoretic premise. The policy proof below does
-- not supply a semantics or a soundness proof for Omega's Rust type checker.
def KernelSound (m : Interpretation) (c : Observed) : Prop :=
  c.closed = true → c.kernelChecked = true →
    (∀ i ∈ c.uses, m.grant c.key i) → m.goal c.key

theorem caller_sound (m : Interpretation) (r : Request) (c : Observed)
    (admitted : accept r c = true) (kernel : KernelSound m c)
    (authorized : ∀ i ∈ r.grants, m.grant r.key i) : m.goal r.key := by
  obtain ⟨⟨⟨⟨_, key⟩, closed⟩, checked⟩, subset⟩ := accepted r c admitted
  rw [← key]
  exact kernel closed checked (fun i hi => key ▸ authorized i (subset i hi))

-- A theorem may justify a grant in a second request only when the caller
-- supplies the semantic connection for that precise signature and ordinal.
theorem compose (m : Interpretation) (first second : Request) (a b : Observed)
    (firstOK : accept first a = true) (secondOK : accept second b = true)
    (ka : KernelSound m a) (kb : KernelSound m b)
    (base : ∀ i ∈ first.grants, m.grant first.key i)
    (slot : Nat) (provides : m.goal first.key → m.grant second.key slot)
    (remaining : ∀ i ∈ second.grants, i ≠ slot → m.grant second.key i) :
    m.goal second.key := by
  have proven := caller_sound m first a firstOK ka base
  apply caller_sound m second b secondOK kb
  intro i hi
  by_cases h : i = slot
  · exact h ▸ provides proven
  · exact remaining i hi h

-- Batch success transfers each individual policy obligation to its caller.
theorem batch_sound (m : Interpretation) (batch : List (Request × Observed))
    (ok : batch.all (fun entry => accept entry.1 entry.2) = true)
    (kernels : ∀ p ∈ batch, KernelSound m p.2)
    (grants : ∀ p ∈ batch, ∀ i ∈ p.1.grants, m.grant p.1.key i) :
    ∀ p ∈ batch, m.goal p.1.key := by
  intro p hp
  exact caller_sound m p.1 p.2 (each _ ok p hp) (kernels p hp) (grants p hp)

#print axioms accepted
#print axioms caller_sound
#print axioms compose
#print axioms batch_sound

end Omega.Admission

-- Finite differential cases for the production single-actual API. The keys
-- here stand for the two distinct encodings constructed by the Rust program.
def main : IO Unit := do
  for sourceMatches in [false, true] do
    for goalMatches in [false, true] do
      for closed in [false, true] do
        for typed in [false, true] do
          for mask in [0, 1, 2, 3] do
            let grants := ([0, 1] : List Nat).filter (fun i => mask.testBit i)
            let r : Omega.Admission.Request :=
              ⟨if sourceMatches then "P" else "other", if goalMatches then [0] else [1], grants⟩
            let c : Omega.Admission.Observed := ⟨"P", [0], closed, typed, [0, 1]⟩
            IO.println s!"{sourceMatches} {goalMatches} {closed} {typed} {mask} {Omega.Admission.accept r c}"
