import PsiParallelRefinement
import PsiScopesSafety

namespace Omega.Synchronization.Parallel
open Omega.Synchronization.Psi

variable {n : Nat} {env : V3.AdmittedEnvironment} {a : Artifact} {s : State n}

def attempt (s : State n) (i : Fin n) (d : Bool) :=
  respond (view s i) d (observed s.mem.cells (view s i))

theorem attempt_exact (path : Reachable env a s) (i : Fin n) (d : Bool) :
    attempt s i d = Nested.next? (view s) i d := by
  have ok := refinement path
  obtain ⟨_, agree, same⟩ := ok.shared
  exact response_exact agree same ok.ids i d

def Blocked (s : State n) (g : Fin n → Prop) (i : Fin n) : Prop :=
  Nested.finished (view s i) = false ∧ (∃ d, attempt s i d = none) ∧
    match (view s i).code with
    | .acquire x _ => ∃ j, g j ∧ x ∈ Nested.owned (view s j)
    | _ => True

def InternalDeadlock (s : State n) : Prop :=
  ∃ g : Fin n → Prop, (∃ i, g i) ∧ ∀ i, g i → Blocked s g i

theorem parallel_deadlock_free (path : Reachable env a s) : ¬ InternalDeadlock s := by
  rintro ⟨g, live, closed⟩
  refine (V3.production_safe (refinement path).path).1 ⟨g, live, fun i mem => ?_⟩
  have blocked := closed i mem
  cases code : (view s i).code <;>
    simpa [Blocked, Nested.Blocked, attempt_exact path, code] using blocked

theorem suspended_safe (path : Reachable env a s) (g : Fin n → Nat → Prop)
    (closed : ∀ i k, g i k → Nested.FrameBlocked (view s) g i k) : ∀ i k, ¬ g i k :=
  (V3.production_safe (refinement path).path).2.2.1 g closed

theorem ownership (path : Reachable env a s) :
    Nested.Ownership.Exclusive (view s) ∧ ∀ x, x < 16 →
      (s.mem.cells x = true ↔ ∃ i, x ∈ Nested.owned (view s i)) ∧
      (s.mem.cells (16+x) = true ↔ ∃ i, x ∈ (view s i).sent) := by
  have ok := refinement path
  obtain ⟨_, agree, same⟩ := ok.shared
  refine ⟨(V3.production_safe ok.path).2.1, fun x lt => ?_⟩
  rw [(same x lt).1, (same x lt).2, agree.1, agree.2]
  simp [Nested.free, Nested.ready]

theorem execution_admitted (path : Reachable env a s) :
    Admitted a ∧ V3.productionAdmitted a.psi ∧ a.linked = table a.arch ∧ 2 ≤ a.cpus := by
  obtain ⟨_, cpus, linked, _⟩ := (refinement path).checked
  exact ⟨(refinement path).checked, V3.execution_admitted (refinement path).path, linked, cpus⟩

theorem primitive_safe (path : Reachable env a s) {i q}
    (call : request (view s i) = some q) (samples : Nat → Bool) (r : Scratch) :
    valid q ∧
    let old := samples (instant a.arch q.kind)
    execute a.arch samples 4 0 ((a.linked.drop (slot q.kind * 12)).take 12) r =
      some ([expectedAccess a.arch q.kind old], word old) := by
  refine ⟨valid_request ((refinement path).ids i) call, ?_⟩
  rw [(execution_admitted path).2.2.1]
  exact table_execution _ _ _ _

theorem stale_rejected {b : Artifact} (old : Admitted a)
    (same : a.psi.evidence = b.psi.evidence) (changedInput : a.psi.input ≠ b.psi.input) :
    ¬ Reachable env b s := by
  obtain ⟨_, _, _, valid, _⟩ := old
  exact fun path => V3.stale_rejected ⟨_, valid⟩ same changedInput (refinement path).path

theorem missing_rejected (missing : a.psi.evidence = none) : ¬ Reachable env a s :=
  fun path => V3.missing_rejected missing (refinement path).path

theorem scoped_safe {gen source image cert tag cpus linked k}
    (ok : prepare "scoped" gen source image cert tag cpus linked = some (a,k))
    (path : Reachable env a s) :
    ¬ InternalDeadlock s ∧ ∃ es ranks, Scopes.parse source = some es ∧
      a.psi.evidence = some (V3.certificate a.psi.input ranks) ∧
      ∀ e ∈ es, Scopes.verify (rank ranks) [] [] [] e = true := by
  obtain ⟨bound, _, _, _, ref, _⟩ := prepare_exact ok
  obtain ⟨_, lowered, eq⟩ := Option.map_eq_some_iff.mp ref
  have sourceEq := congrArg Prod.snd eq
  have fmt := congrArg Prod.fst eq
  exact ⟨parallel_deadlock_free path, Scopes.source_checked
    (lowered.trans (congrArg some sourceEq)) fmt.symm (V3.start_exact.mpr bound.2.2.1)⟩

#print axioms attempt_exact
#print axioms parallel_deadlock_free
#print axioms suspended_safe
#print axioms ownership
#print axioms execution_admitted
#print axioms primitive_safe
#print axioms stale_rejected
#print axioms missing_rejected
#print axioms scoped_safe

end Omega.Synchronization.Parallel
