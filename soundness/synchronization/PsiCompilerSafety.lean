import PsiCompilerGate

namespace Omega.Synchronization.Compiler
open Psi

abbrev AdmittedEnvironment := V3.AdmittedEnvironment
abbrev InternalDeadlock := V3.InternalDeadlock

def ExecutableReachable (env : AdmittedEnvironment) (e : Executable) (s : V3.Snapshot) :=
  ∃ a, load e = some a ∧ V3.ProductionReachable env a s

def run (e : Executable) : Option V3.Snapshot := do
  let a ← load e
  V3.run a false

variable {p : OmegaProgram} {e : Executable} {s : V3.Snapshot} {env : AdmittedEnvironment}

theorem compilation_admitted (h : CompilesSuccessfully p e) :
    e.expected = p ∧ ∃ a, load e = some a ∧ V3.productionAdmitted a := by
  obtain ⟨_, ok⟩ := h
  obtain ⟨same, _, a, _, _, _, loaded, bound⟩ := compile_exact ok
  exact ⟨same, a, loaded, bound⟩

-- Equivalence rules out both unchecked entry and vacuous success.
theorem executable_iff (env : AdmittedEnvironment) (e : Executable) :
    (∃ s, ExecutableReachable env e s) ↔ CompilesSuccessfully e.expected e := by
  constructor
  · rintro ⟨_, _, ok, _⟩
    exact (load_exact ok).1
  · intro h
    obtain ⟨_, a, ok, accepted⟩ := compilation_admitted h
    obtain ⟨s, path⟩ := (V3.reachable_iff env a).mpr accepted
    exact ⟨s, a, ok, path⟩

theorem run_iff (e : Executable) : (∃ s, run e = some s) ↔ CompilesSuccessfully e.expected e := by
  constructor
  · rintro ⟨_, done⟩
    obtain ⟨_, ok, _⟩ := Option.bind_eq_some_iff.mp done
    exact (load_exact ok).1
  · intro h
    obtain ⟨_, a, ok, accepted⟩ := compilation_admitted h
    obtain ⟨s, final⟩ := (V3.run_iff a false).mpr accepted
    exact ⟨s, by simp [run, ok, final]⟩

def Corresponds (body : Body) (s : V3.Snapshot) : Prop :=
  ∃ workers : Nested.State 1, s = ⟨1, workers⟩ ∧
    ∃ x, SourceReachable body x ∧ invariant x ∧ related x (workers 0)

theorem execution_refines (path : ExecutableReachable env e s) :
    CompilesSuccessfully e.expected e ∧ ¬ InternalDeadlock s ∧
      ∃ body, extract e.expected.source = some body ∧ Corresponds body s := by
  obtain ⟨a, loaded, reach⟩ := path
  obtain ⟨compiled, _, body, src, _, _, start⟩ := load_exact loaded
  refine ⟨compiled, (V3.production_safe reach).1, body, src, ?_⟩
  obtain ⟨program, opened, _, steps⟩ := V3.origin reach
  have identity := Option.some.inj (opened.symm.trans start)
  cases s with
  | mk n workers =>
    change V3.Kernel.mk n program = V3.Kernel.mk 1 _ at identity
    cases identity
    obtain ⟨x, path, rel⟩ := runtime_refines steps
    exact ⟨_, rfl, x, path, source_safe (source_exact src).2 path, rel⟩

theorem omega_deadlock_free (p : OmegaProgram) (e : Executable)
    (h : CompilesSuccessfully p e) (env : AdmittedEnvironment) :
    ∀ s, ExecutableReachable env e s → ¬ InternalDeadlock s := by
  obtain ⟨_, a, ok, bound⟩ := compilation_admitted h
  rintro state ⟨b, loaded, path⟩
  cases Option.some.inj (loaded.symm.trans ok)
  exact V3.production_deadlock_free _ bound env state path

theorem run_safe (done : run e = some s) :
    CompilesSuccessfully e.expected e ∧ ¬ InternalDeadlock s ∧
    ∃ body, extract e.expected.source = some body ∧ SourceReachable body .done := by
  obtain ⟨a, loaded, ran⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_, reach, finished⟩ := V3.run_safe ran
  obtain ⟨ok, safe, body, src, workers, eq, x, path, inv, rel⟩ :=
    execution_refines (e := e) (env := .arbitrary) (s := s) ⟨a, loaded, reach⟩
  refine ⟨ok, safe, body, src, ?_⟩
  subst s
  cases x with
  | done => exact path
  | trap => contradiction
  | pending xs b =>
    have nonempty (ys : Body) : Nested.straight (lower ys) ≠ .ret := by
      induction ys with
      | nil => simp [lower, Nested.straight]
      | cons e _ ih => cases e <;> simp [lower, Nested.straight, ih]
    have fin : Nested.finished (workers 0) = true := finished 0
    cases h : (workers 0).code <;> simp [Nested.finished, h] at fin
    exact False.elim (nonempty xs (rel.2.2.2.symm.trans h))

#print axioms compilation_admitted
#print axioms executable_iff
#print axioms run_iff
#print axioms execution_refines
#print axioms omega_deadlock_free
#print axioms run_safe

end Omega.Synchronization.Compiler
