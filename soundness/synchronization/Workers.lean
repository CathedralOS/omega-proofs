/- A closed core language of workers with exclusive locks, nonblocking
   attempts, nondeterministic branches and latched signals. The admission
   test examines code, not the schedule or a proposed set of blocked workers. -/
namespace Omega.Synchronization.Workers

inductive Code where
  | done
  | acquire (lock : Nat) (next : Code)
  | release (lock : Nat) (next : Code)
  | attempt (lock : Nat) (success failure : Code)
  | branch (left right : Code)
  | publish (signal : Nat) (next : Code)
  | wait (signal : Nat) (next : Code)

structure Worker where
  held : List Nat
  sent : List Nat
  code : Code

abbrev State (count : Nat) := Fin count → Worker

def initial {count : Nat} (program : Fin count → Code) : State count :=
  fun worker => ⟨[], [], program worker⟩

-- Require an edge from every current hold to every potentially blocking
-- acquisition. Any conservative superset of these edges also suffices.
-- A worker can use its own earlier publication on every incoming path.
def verify (allows : Nat → Nat → Bool) (held sent : List Nat) : Code → Bool
  | .done => held.isEmpty
  | .acquire lock next =>
    (held.all fun prior => allows prior lock) &&
      verify allows (lock :: held) sent next
  | .release lock next => held.contains lock && verify allows (held.erase lock) sent next
  | .attempt lock success failure =>
    (held.contains lock || verify allows (lock :: held) sent success) &&
      verify allows held sent failure
  | .branch left right => verify allows held sent left && verify allows held sent right
  | .publish signal next => verify allows held (signal :: sent) next
  | .wait signal next => sent.contains signal && verify allows held sent next

variable {count : Nat}

def checkEdges (allows : Nat → Nat → Bool) (program : Fin count → Code) : Bool :=
  (List.finRange count).all fun worker => verify allows [] [] (program worker)

def descending (rank : Nat → Nat) (held requested : Nat) : Bool :=
  decide (rank requested < rank held)

def admit (rank : Nat → Nat) (program : Fin count → Code) : Bool :=
  checkEdges (descending rank) program

def Free (state : State count) (lock : Nat) : Prop :=
  ∀ owner, lock ∉ (state owner).held

def Ready (state : State count) (signal : Nat) : Prop :=
  ∃ sender, signal ∈ (state sender).sent

-- Operational semantics do not inspect any certificate. A scheduler can
-- choose any enabled worker. Signal waits can observe other workers, too.
inductive Local (state : State count) : Worker → Worker → Prop where
  | acquire {held sent lock next} (free : Free state lock) :
    Local state ⟨held, sent, .acquire lock next⟩ ⟨lock :: held, sent, next⟩
  | release {held sent lock next} (owns : lock ∈ held) :
    Local state ⟨held, sent, .release lock next⟩ ⟨held.erase lock, sent, next⟩
  | success {held sent lock yes no} (free : Free state lock) :
    Local state ⟨held, sent, .attempt lock yes no⟩ ⟨lock :: held, sent, yes⟩
  | failure {held sent lock yes no} (busy : ¬ Free state lock) :
    Local state ⟨held, sent, .attempt lock yes no⟩ ⟨held, sent, no⟩
  | left {held sent first second} :
    Local state ⟨held, sent, .branch first second⟩ ⟨held, sent, first⟩
  | right {held sent first second} :
    Local state ⟨held, sent, .branch first second⟩ ⟨held, sent, second⟩
  | publish {held sent signal next} :
    Local state ⟨held, sent, .publish signal next⟩ ⟨held, signal :: sent, next⟩
  | wait {held sent signal next} (ready : Ready state signal) :
    Local state ⟨held, sent, .wait signal next⟩ ⟨held, sent, next⟩

inductive Reaches (program : Fin count → Code) : State count → Prop where
  | start : Reaches program (initial program)
  | step {before after : State count} (previous : Reaches program before) (active : Fin count)
      (runs : Local before (before active) (after active))
      (others : ∀ worker, worker ≠ active → after worker = before worker) :
      Reaches program after

def Valid (allows : Nat → Nat → Bool) (worker : Worker) : Prop :=
  verify allows worker.held worker.sent worker.code = true

variable {allows : Nat → Nat → Bool} {program : Fin count → Code} {state : State count}

private theorem local_preserves {before after : Worker} (runs : Local state before after)
    (worker : Fin count) (here : state worker = before)
    (valid : Valid allows before) : Valid allows after := by
  cases runs <;> simp only [Valid, verify, Bool.and_eq_true, Bool.or_eq_true] at valid ⊢
  case acquire => exact valid.2
  case release => exact valid.2
  case success free =>
    rcases valid.1 with owned | checked
    · have absent := free worker
      rw [here] at absent
      exact False.elim (absent (List.contains_iff_mem.mp owned))
    · exact checked
  case failure => exact valid.2
  case left => exact valid.1
  case right => exact valid.2
  case publish => exact valid
  case wait => exact valid.2

theorem preservation (accepted : checkEdges allows program = true) (path : Reaches program state) :
    ∀ worker, Valid allows (state worker) := by
  induction path with
  | start =>
    intro worker
    exact List.all_eq_true.mp accepted worker (by simp)
  | step _ active runs others ih =>
    intro worker
    by_cases same : worker = active
    · subst worker
      exact local_preserves runs active rfl (ih active)
    · rw [others worker same]
      exact ih worker

-- A participant unable to proceed may also be stranded at exit while
-- retaining a lock, or at a release it cannot perform. For acquisition
-- a holder must belong to the group. Other workers can remain runnable.
def Blocked (state : State count) (group : Fin count → Prop) (worker : Fin count) : Prop :=
  match (state worker).code with
  | .done => (state worker).held ≠ []
  | .release lock _ => lock ∉ (state worker).held
  | .wait signal _ => ¬ Ready state signal
  | .acquire lock _ => ∃ owner, group owner ∧ lock ∈ (state owner).held
  | .attempt .. | .branch .. | .publish .. => False

-- A checked worker that is stuck must be acquiring a lock held inside
-- its group. Every one of its current holds contributes an edge.
theorem blocked_acquisition (accepted : checkEdges allows program = true)
    (path : Reaches program state) (group : Fin count → Prop)
    (closed : ∀ worker, group worker → Blocked state group worker) :
    ∀ worker, group worker → ∃ lock owner,
      group owner ∧ lock ∈ (state owner).held ∧
      ∀ prior ∈ (state worker).held, allows prior lock = true := by
    intro worker stuck
    have valid := preservation accepted path worker
    have stopped := closed worker stuck
    unfold Valid at valid
    unfold Blocked at stopped
    cases op : (state worker).code <;>
      simp [op, verify] at valid stopped
    case done => exact False.elim (stopped valid)
    case acquire lock next =>
      obtain ⟨owner, member, holds⟩ := stopped
      exact ⟨lock, owner, member, holds, valid.1⟩
    case release => exact False.elim (stopped valid.1)
    case wait => exact False.elim (stopped ⟨worker, valid.1⟩)

variable {rank : Nat → Nat}

theorem deadlock_free (accepted : admit rank program = true) (path : Reaches program state)
    (group : Fin count → Prop) (closed : ∀ worker, group worker → Blocked state group worker) :
    ∀ worker, ¬ group worker := by
  have waits := blocked_acquisition (allows := descending rank) accepted path group closed
  have exclude : ∀ limit worker, group worker →
      ∀ held ∈ (state worker).held, rank held < limit → False := by
    intro limit
    induction limit with
    | zero => exact fun _ _ _ _ below => Nat.not_lt_zero _ below
    | succ limit ih =>
      intro worker member held owns below
      obtain ⟨lock, owner, stuck, busy, smaller⟩ := waits worker member
      exact ih owner stuck lock busy (Nat.lt_of_lt_of_le (of_decide_eq_true (smaller held owns)) (Nat.le_of_lt_succ below))
  intro worker member
  obtain ⟨lock, owner, stuck, busy, _⟩ := waits worker member
  exact exclude _ owner stuck lock busy (Nat.lt_succ_self _)

-- An operational corollary. If any worker has code left, at least one
-- local step is enabled and can extend the execution. The stronger
-- subset theorem above also rules out unrelated work masking deadlock.
theorem progress (accepted : admit rank program = true) (path : Reaches program state)
    (pending : ∃ worker, (state worker).code ≠ .done) :
    ∃ worker, ∃ after : State count, Local state (state worker) (after worker) ∧ Reaches program after := by
  classical
  let active := fun worker => (state worker).code ≠ .done
  have enabled : ∃ worker next, Local state (state worker) next := by
    apply Classical.byContradiction
    intro none
    have closed : ∀ worker, active worker → Blocked state active worker := by
      intro worker unfinished
      have valid := preservation (allows := descending rank) accepted path worker
      have cannot : ∀ next, ¬ Local state (state worker) next :=
        fun next runs => none ⟨worker, next, runs⟩
      unfold Blocked
      unfold active at unfinished
      unfold Valid at valid
      cases here : state worker with
      | mk held sent code =>
        rw [here] at unfinished valid cannot
        cases code <;> simp only [verify, Bool.and_eq_true, List.contains_iff_mem] at valid
        case done => exact False.elim (unfinished rfl)
        case acquire lock next =>
          by_cases free : Free state lock
          · exact False.elim (cannot _ (.acquire free))
          · unfold Free at free
            obtain ⟨owner, owns⟩ := Classical.not_forall.mp free
            have busy := Classical.byContradiction owns
            have running : active owner := by
              intro finished
              have ownerValid := preservation (allows := descending rank) accepted path owner
              unfold Valid at ownerValid
              simp [finished, verify] at ownerValid
              simp [ownerValid] at busy
            exact ⟨owner, running, busy⟩
        case release => exact False.elim (cannot _ (.release valid.1))
        case attempt lock yes no =>
          by_cases free : Free state lock
          · exact False.elim (cannot _ (.success free))
          · exact False.elim (cannot _ (.failure free))
        case branch => exact False.elim (cannot _ .left)
        case publish => exact False.elim (cannot _ .publish)
        case wait =>
          exact fun ready => cannot _ (.wait ready)
    obtain ⟨worker, unfinished⟩ := pending
    exact deadlock_free accepted path active closed worker unfinished
  obtain ⟨worker, next, runs⟩ := enabled
  let after : State count := fun other => if other = worker then next else state other
  have step : Local state (state worker) (after worker) := by simpa [after] using runs
  exact ⟨worker, after, step, .step path worker step (fun other distinct => by simp [after, distinct])⟩

private def pair (first second : Nat) : Code :=
  .acquire first (.acquire second (.release second (.release first .done)))

example : admit id (fun _ : Fin 5 => pair 2 1) = true := by decide
example : admit id (fun _ : Fin 2 => .branch (pair 2 1) (pair 1 2)) = false := by decide
example : admit id (fun _ : Fin 1 => .acquire 1 .done) = false := by decide
example : admit id (fun _ : Fin 3 => .publish 3 (.wait 3 .done)) = true := by decide
example : admit id (fun _ : Fin 3 => .wait 3 (.publish 3 .done)) = false := by decide
example : admit id (fun _ : Fin 2 => .attempt 1 (.release 1 .done) .done) = true := by decide

end Omega.Synchronization.Workers

#print axioms Omega.Synchronization.Workers.preservation
#print axioms Omega.Synchronization.Workers.blocked_acquisition
#print axioms Omega.Synchronization.Workers.deadlock_free

#print axioms Omega.Synchronization.Workers.progress
