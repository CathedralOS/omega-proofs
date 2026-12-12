import PsiParallelCells
import PsiScopes

namespace Omega.Synchronization.Parallel
open Omega.Synchronization.Psi

structure Artifact where
  psi : V3.ProductionArtifact
  arch : Arch
  cpus : Nat
  linked : Bytes

-- Each guest worker gets one dedicated task. The OS may oversubscribe
-- processors but the parallel profile requires a multi-CPU affinity set.
def start (a : Artifact) : Option V3.Kernel := do
  guard (2 ≤ a.cpus ∧ a.linked = table a.arch)
  let k ← V3.start a.psi
  guard (1 ≤ k.count ∧ k.count ≤ 16)
  guard ((List.finRange k.count).all fun i => Nested.validIds (k.program i))
  return k

def Certified (a : Artifact) (k : V3.Kernel) : Prop :=
  2 ≤ a.cpus ∧ a.linked = table a.arch ∧ V3.Bound a.psi k ∧
    1 ≤ k.count ∧ k.count ≤ 16 ∧ ∀ i, Nested.validIds (k.program i) = true

def Admitted (a : Artifact) : Prop := ∃ k, Certified a k

variable {a : Artifact} {k : V3.Kernel}

theorem start_exact : start a = some k ↔ Certified a k := by
  constructor
  · intro h
    obtain ⟨_, machine, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, opened, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, count, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, ids, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    simp [guard, failure] at machine count ids
    exact ⟨machine.1, machine.2, V3.start_exact.mp opened, count.1, count.2, ids⟩
  · rintro ⟨lanes, linked, bound, lo, hi, ids⟩
    simp [start, guard, lanes, linked, V3.start_exact.mpr bound, lo, hi, ids]

-- Mode, generation and reference are pinned at host build. The scoped
-- mode independently reconstructs the v2 input before checking evidence.
def reference (mode : String) (source : ByteArray) : Option (V3.Format × ByteArray) :=
  match mode with
  | "v1" => some (.compact, source)
  | "v2" => some (.nested, source)
  | "saved" => some (.saved, source)
  | "scoped" => (Scopes.lower source).map (fun ref => (.nested, ref))
  | _ => none

def platform : UInt32 → Option Arch
  | 1 => some .x64
  | 2 => some .arm64
  | _ => none

def prepare (mode : String) (gen source image cert : ByteArray)
    (tag : UInt32) (cpus : Nat) (linked : Bytes) : Option (Artifact × V3.Kernel) := do
  let arch ← platform tag
  let (fmt, ref) ← reference mode source
  let a : Artifact := ⟨⟨⟨fmt, gen, ref, image⟩, some cert.data.toList⟩, arch, cpus, linked⟩
  let k ← start a
  return (a, k)

theorem prepare_exact {mode gen source image cert tag cpus linked}
    (ok : prepare mode gen source image cert tag cpus linked = some (a, k)) :
    Certified a k ∧ platform tag = some a.arch ∧ a.cpus = cpus ∧ a.linked = linked ∧
    reference mode source = some (a.psi.input.format, a.psi.input.source) ∧
    a.psi.input.generation = gen ∧ a.psi.input.image = image ∧
    a.psi.evidence = some cert.data.toList := by
  obtain ⟨arch, supported, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨fmt, ref⟩, sourceOK, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, opened, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj eq
  exact ⟨start_exact.mp opened, supported, rfl, rfl, sourceOK, rfl, rfl, rfl⟩

#print axioms start_exact
#print axioms prepare_exact

end Omega.Synchronization.Parallel
