import PsiNative

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

-- Policy is fixed by the host build. No runtime path supplies either
-- the expected source or the generation, and no mode issues evidence.
structure Policy where
  generation : ByteArray
  source : ByteArray

def artifact (policy : Policy) (fmt : V3.Format) (image cert elf : ByteArray) : NativeArtifact :=
  ⟨⟨⟨fmt, policy.generation, policy.source, image⟩, some cert.data.toList⟩, elf.data.toList⟩

def selectFormat : String → Option V3.Format
  | "saved" => some .saved
  | "v1" => some .compact
  | _ => none

def request (policy : Policy) (mode : String) (image cert elf : ByteArray) :
    Option ByteArray := do
  let fmt ← selectFormat mode
  let _ ← authorize (artifact policy fmt image cert elf)
  return elf

theorem request_exact {policy : Policy} {mode : String} {image cert elf page : ByteArray} :
    request policy mode image cert elf = some page ↔
      page = elf ∧ ∃ fmt, selectFormat mode = some fmt ∧
        NativeAdmitted (artifact policy fmt image cert page) := by
  constructor
  · intro h
    obtain ⟨fmt, format, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, opened, same⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj same
    obtain ⟨row, valid, _⟩ := authorize_exact.mp opened
    exact ⟨rfl, fmt, format, row, valid⟩
  · rintro ⟨rfl, fmt, format, row, valid⟩
    simp [request, format, authorize_exact.mpr ⟨row, valid, rfl⟩]

#print axioms request_exact
end Omega.Synchronization.X64
