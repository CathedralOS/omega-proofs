import PsiParallelGate

namespace Omega.Synchronization.Parallel
open Omega.Synchronization.Psi Omega.Synchronization.X64

-- An atomic access linearizes even when preempted before the return.
-- Its result remains private and cannot be resampled on resume.
def resume (t : Nested.Thread) (d old : Bool) : Nested.Thread :=
  (respond t d old).getD t

inductive Worker where
  | active (t : Nested.Thread)
  | returning (t : Nested.Thread) (deliver old : Bool)

def project : Worker → Nested.Thread
  | .active t => t
  | .returning t d old => resume t d old

structure State (n : Nat) where
  workers : Fin n → Worker
  mem : Memory n

variable {n : Nat} {a : Artifact} {env : V3.AdmittedEnvironment}

def view (s : State n) : Nested.State n := fun i => project (s.workers i)
def initial (p : Nested.Program n) : State n :=
  ⟨fun i => .active (Nested.initial p i), initialMemory n⟩

def change (s : State n) (i : Fin n) (w : Worker) (m : Memory n) : State n :=
  ⟨fun j => if j = i then w else s.workers j, m⟩

theorem view_change (s : State n) (i w m) :
    view (change s i w m) = Nested.update (view s) i (project w) := by
  funext j
  by_cases eq : j = i <;> simp [view, change, Nested.update, eq]

private theorem unchanged (s : Nested.State n) (i : Fin n) :
    Nested.update s i (s i) = s := by
  funext j
  by_cases eq : j = i <;> simp [Nested.update, eq]

-- Only linearization is labelled as a worker attempt. OS descheduling,
-- a private return and permitted memory-system steps can occur anywhere.
inductive Move (env : V3.AdmittedEnvironment) (arch : Arch) (s : State n) :
    Option (Fin n) → State n → Prop where
  | preempt : Move env arch s none s
  | background {m} (event : Background arch s.mem m) :
      Move env arch s none { s with mem := m }
  | complete {i t d old} (saved : s.workers i = .returning t d old) :
      Move env arch s none (change s i (.active (resume t d old)) s.mem)
  | issue {i t d old m} (running : s.workers i = .active t)
      (deliver : V3.allowed env d) (ran : access arch s.mem i t = some (old, m)) :
      Move env arch s (some i) (change s i (.returning t d old) m)

inductive Reachable (env : V3.AdmittedEnvironment) (a : Artifact) :
    {n : Nat} → State n → Prop where
  | launch {k : V3.Kernel} (opened : start a = some k) :
      Reachable env a (initial k.program)
  | next {n : Nat} {s u : State n} {label : Option (Fin n)}
      (path : Reachable env a s) (event : Move env a.arch s label u) : Reachable env a u

structure Sound (env : V3.AdmittedEnvironment) (a : Artifact) (s : State n) : Prop where
  checked : Admitted a
  path : V3.ProductionReachable env a.psi ⟨n, view s⟩
  ids : Coop.safeIds (view s)
  shared : ∃ r, Coop.Agrees (view s) r ∧ Matches s.mem.cells r

variable {s u : State n} {label : Option (Fin n)}

private theorem stable (ok : Sound env a s) (workers : view u = view s)
    (bits : u.mem.cells = s.mem.cells) : Sound env a u := by
  obtain ⟨cert, path, ids, r, agree, same⟩ := ok
  constructor
  · exact cert
  · rw [workers]; exact path
  · rw [workers]; exact ids
  · rw [workers, bits]; exact ⟨r, agree, same⟩

theorem preserve (ok : Sound env a s) (event : Move env a.arch s label u) :
    Sound env a u := by
  cases event with
  | preempt => exact ok
  | background e => exact stable ok rfl (background_cells e)
  | @complete i t d old saved =>
    refine stable ok ?_ rfl
    have eq : view s i = resume t d old := by simp [view, saved, project]
    rw [view_change, project, ← eq, unchanged]
  | @issue i t d old m running delivery ran =>
    have eq : view s i = t := by simp [view, running, project]
    subst t
    obtain ⟨after, actual, result⟩ := access_exact a.arch s.mem i (view s i)
    rw [actual] at ran
    cases Option.some.inj ran
    obtain ⟨r, agree, same⟩ := ok.shared
    have sync := response_exact agree same ok.ids i d
    cases answer : respond (view s i) d (observed s.mem.cells (view s i)) with
    | none =>
      apply stable ok
      · rw [view_change, project, resume, answer, Option.getD_none, unchanged]
      · exact result.trans (refusal_stable answer)
    | some t =>
      have next := sync.symm.trans answer
      have control := V3.ProductionReachable.advance ok.path delivery next
      have use := Coop.preserve agree (V3.production_safe ok.path).2.1
        (Nat.lt_trans (Coop.index_lt (ok.ids i)) (by decide)) next
      constructor
      · exact ok.checked
      · rw [view_change, project, resume, answer, Option.getD_some]; exact control
      · rw [view_change, project, resume, answer, Option.getD_some]
        exact (Coop.advance ok.ids next).1
      · rw [view_change, project, resume, answer, Option.getD_some]
        refine ⟨_, use, ?_⟩
        exact result.symm ▸ changed_exact same (ok.ids i) answer

theorem refinement (path : Reachable env a s) : Sound env a s := by
  induction path with
  | launch opened =>
    have cert := start_exact.mp opened
    refine ⟨⟨_, cert⟩, .launch (V3.start_exact.mpr cert.2.2.1), ?_,
      ⟨_, Coop.initial_agrees _, ?_⟩⟩
    · exact fun i => ⟨cert.2.2.2.2.2 i, by simp [view, initial, project, Nested.initial]⟩
    · simp [initial, initialMemory, Matches]
  | next _ event before => exact preserve before event

#print axioms preserve
#print axioms refinement

end Omega.Synchronization.Parallel
