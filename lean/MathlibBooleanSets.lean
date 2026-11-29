module

public import Mathlib.Data.Bool.Set
import all Mathlib.Data.Bool.Set
import Lean

public section

namespace OmegaProofs.BooleanSets

open Set

theorem allBooleans : (univ : Set Bool) = {false, true} := Bool.univ_eq
theorem image {A : Type*} (f : Bool → A) : range f = {f false, f true} := Bool.range_eq f
theorem complement (b : Bool) : ({b}ᶜ : Set Bool) = {!b} := Bool.compl_singleton b

theorem privateUniverse : (univ : Set Bool) = {false, true} := Bool.univ_eq._proof_1_1
theorem privateImage : ∀ {A : Type*} (f : Bool → A), range f = {f false, f true} :=
  @Bool.range_eq._proof_1_1
theorem privateComplement : ∀ b : Bool, ({b}ᶜ : Set Bool) = {!b} :=
  @Bool.compl_singleton._proof_1_1

open Lean Elab Command in
run_elab
  let root := Name.num `_private.Mathlib.Data.Bool.Set 0
  for (wrapper, suffix) in [(`OmegaProofs.BooleanSets.privateUniverse, `Bool.univ_eq._proof_1_1),
      (`OmegaProofs.BooleanSets.privateImage, `Bool.range_eq._proof_1_1),
      (`OmegaProofs.BooleanSets.privateComplement, `Bool.compl_singleton._proof_1_1)] do
    let .thmInfo info ← getConstInfo wrapper | throwError "expected a theorem {wrapper}"
    let .const actual _ := info.value | throwError "expected direct reference in {wrapper}"
    unless actual == root ++ suffix do throwError "unexpected private constant {actual}"

-- Set extensionality reduces all three equalities to the membership statements.
example {S T : Set Bool} : S = T ↔ ∀ x, x ∈ S ↔ x ∈ T := Set.ext_iff
example (x : Bool) : x ∈ ({false, true} : Set Bool) ↔ x = false ∨ x = true := Iff.rfl
example (x b : Bool) : (x ∈ ({b}ᶜ : Set Bool) ↔ x ≠ b) ∧ (x ∈ ({!b} : Set Bool) ↔ x = !b) :=
  ⟨Iff.rfl, Iff.rfl⟩

example {A : Type*} (f : Bool → A) (y : A) :
    (y ∈ range f ↔ ∃ b, y = f b) ∧ (y ∈ ({f false, f true} : Set A) ↔ y = f false ∨ y = f true) := by
  exact ⟨exists_congr fun _ => eq_comm, Iff.rfl⟩

-- These are the case split and equality transport used for arbitrary f.
example (b : Bool) (Q : Prop) (off : b = false → Q) (on : b = true → Q) : Q := by
  cases b with
  | false => exact off rfl
  | true => exact on rfl
example {A : Type*} (f : Bool → A) : ∀ {x z}, x = z → f x = f z := fun h => congrArg f h

#print axioms allBooleans
#print axioms image
#print axioms complement
#print axioms privateUniverse
#print axioms privateImage
#print axioms privateComplement

end OmegaProofs.BooleanSets
