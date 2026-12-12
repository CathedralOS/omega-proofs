import PsiElf
import PsiX86Refinement

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

structure NativeArtifact where
  psi : V3.ProductionArtifact
  elf : Bytes

-- The proposed translation is untrusted. The authority is the current v3
-- binding and the exact ELF, including all loader fields and all padding.
def authorize (a : NativeArtifact) : Option Nat := do
  guard (a.psi.input.format ≠ .nested)
  let _ ← V3.start a.psi
  let [row] ← reference? a.psi.input.source | none
  guard (row.all fun op => decide (operand op < 32))
  let code := text row
  guard (fits code)
  guard (a.elf = link code)
  return code.length

def Certified (a : NativeArtifact) (row : List Op) : Prop :=
  a.psi.input.format ≠ .nested ∧ V3.Bound a.psi (V3.straight [row]) ∧
  reference? a.psi.input.source = some [row] ∧
  (∀ op ∈ row, operand op < 32) ∧ fits (text row) = true ∧ a.elf = link (text row)

def NativeAdmitted (a : NativeArtifact) := ∃ row, Certified a row

variable {a : NativeArtifact} {size : Nat} {row : List Op}

private theorem origin {k : V3.Kernel} (fmt : a.psi.input.format ≠ .nested)
    (opened : V3.start a.psi = some k)
    (ref : reference? a.psi.input.source = some [row]) : k = V3.straight [row] := by
  have id := (V3.start_safe opened).1
  unfold V3.Identity at id
  cases tag : a.psi.input.format <;> simp [tag, ref] at id fmt <;> grind

theorem authorize_exact :
    authorize a = some size ↔ ∃ row, Certified a row ∧ size = (text row).length := by
  constructor
  · intro h
    unfold authorize at h
    obtain ⟨_, fmt, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, opened, more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rows, ref, last⟩ := Option.bind_eq_some_iff.mp more
    split at last
    · rename_i row
      obtain ⟨_, ids, rest⟩ := Option.bind_eq_some_iff.mp last
      obtain ⟨_, fit, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_, eq, len⟩ := Option.bind_eq_some_iff.mp rest
      simp [guard, failure] at fmt ids fit eq
      have same := origin (a := a) fmt opened ref
      subst k
      exact ⟨row, ⟨fmt, V3.start_exact.mp opened, ref, ids, fit, eq⟩,
        (Option.some.inj len).symm⟩
    · contradiction
  · rintro ⟨row, ⟨fmt, bound, ref, ids, fit, eq⟩, rfl⟩
    simp [authorize, guard, fmt, V3.start_exact.mpr bound, ref, ite_eq_left ids, fit, eq]

theorem certified_bytes (cert : Certified a row) :
    Elf.staticRX a.elf ∧ (a.elf.drop 120).take (text row).length = text row ∧
    ∀ i (h : i < (text row).length),
      Elf.loaded a.elf (Elf.entry a.elf + i) = some (text row)[i] := by
  obtain ⟨_, _, _, _, fit, same⟩ := cert
  rw [same]
  exact ⟨layout_link _ fit, fetch_link _ fit, entry_byte_link _ fit⟩

#print axioms authorize_exact
#print axioms certified_bytes
end Omega.Synchronization.X64
