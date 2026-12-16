import Workers
import PsiSerialDispatch

namespace Omega.Synchronization.Compiler.PageLedger
open Workers

-- Keys denote mutex identity, not virtual address. Two workers may share
-- any of the four resources. No assumption of a private ledger or sponsor.
structure Keys where
  allocations : Nat
  bytes : Nat
  sponsor : Nat
  invocation : Nat

def Keys.ledger (k : Keys) := 4*k.allocations + 3
def Keys.backing (k : Keys) := 4*k.bytes + 2
def Keys.shared (k : Keys) := 4*k.sponsor + 1
def Keys.usage (k : Keys) := 4*k.invocation

def rank (id : Nat) := id % 4

-- The close of a scope includes early returns, failed reservations and
-- dropping a guard obtained from a poisoned mutex. Failure before the
-- first acquisition is covered by the empty path. No contention error.
def guardOnly (id : Nat) (next : Code) : Code := .acquire id (.release id next)

-- Both increase_site and release_storage acquire the same pair in
-- this order. The shared guard may drop first when returning a tuple.
-- A failed second lock drops the first guard without running user code.
def accounting (k : Keys) (next : Code) : Code :=
  .acquire k.shared (.branch (.release k.shared next)
    (.acquire k.usage (.branch
      (.release k.usage (.release k.shared next))
      (.release k.shared (.release k.usage next)))))

inductive Operation where
  | allocate | release | resolve | charged | access | charge
  deriving DecidableEq, Repr

structure Call where
  keys : Keys
  op : Operation

-- Model synchronization effects only. In particular, resizing and
-- zero-filling may take work proportional to the requested length.
def emit (call : Call) (next : Code) : Code :=
  let k := call.keys
  let leave := Code.release k.ledger next
  let locked := fun body => Code.acquire k.ledger (.branch leave body)
  match call.op with
  | .allocate =>
    -- No charge, charged, or charged then rolled back by lease Drop
    -- after try_reserve fails. All three paths still own the ledger.
    locked (accounting k (.branch leave (accounting k leave)))
  | .release =>
    -- retire drops the backing guard before the lease shrinks.
    locked (guardOnly k.backing (.branch leave (accounting k leave)))
  | .resolve => locked (guardOnly k.backing leave)
  | .charged => guardOnly k.ledger next
  | .access => guardOnly k.backing next
  | .charge => accounting k next

def program (xs : List Call) : Code := xs.foldr emit .done

private theorem distinct (k : Keys) :
    k.shared ≠ k.usage := by
  simp only [Keys.shared, Keys.usage]
  omega

private theorem ordered (k : Keys) :
    rank k.ledger = 3 ∧ rank k.backing = 2 ∧ rank k.shared = 1 ∧ rank k.usage = 0 := by
  simp only [rank, Keys.ledger, Keys.backing, Keys.shared, Keys.usage]
  omega

theorem prepend (call : Call) {next : Code}
    (ok : verify (descending rank) [] [] next = true) :
    verify (descending rank) [] [] (emit call next) = true := by
  obtain ⟨k,op⟩ := call
  have su := distinct k
  obtain ⟨a,b,c,d⟩ := ordered k
  cases op <;> simp [emit, accounting, guardOnly, verify, descending, a,b,c,d,ok,
    su, Ne.symm su]

variable {count : Nat} (calls : Fin count → List Call)

theorem admitted : admit rank (fun i => program (calls i)) = true := by
  apply List.all_eq_true.mpr
  intro i _
  change verify (descending rank) [] [] (program (calls i)) = true
  generalize calls i = xs
  induction xs with
  | nil => rfl
  | cons call _ ih => exact prepend call ih

-- No blocked subset, even when the rest of the invocation progresses.
theorem no_closed_wait {state : State count}
    (runs : Reaches (fun i => program (calls i)) state)
    (group : Fin count → Prop) (closed : ∀ i, group i → Blocked state group i) :
    ∀ i, ¬ group i :=
  Workers.deadlock_free (admitted calls) runs group closed

theorem progress {state : State count}
    (runs : Reaches (fun i => program (calls i)) state)
    (pending : ∃ i, (state i).code ≠ .done) :
    ∃ i, ∃ after : State count, Local state (state i) (after i) ∧
      Reaches (fun j => program (calls j)) after :=
  Workers.progress (admitted calls) runs pending

-- With just one invocation, a progressing step belongs to it. Every
-- possible choice of early return or cleanup reduces the lock program.
-- Allocation, scalar work and scheduling remain external obligations.
inductive Completes : State 1 → Prop where
  | done (endOfCall : (s 0).code = .done) : Completes s
  | more (can : ∃ w, Local s (s 0) w)
      (all : ∀ t : State 1, Local s (s 0) (t 0) → Completes t) : Completes s

private theorem smaller {s : State 1} {a b : Worker} (step : Local s a b) :
    sizeOf b.code < sizeOf a.code := by
  cases step <;> simp <;> omega

theorem serial {ops : List Call} {s : State 1} (runs : Reaches (fun _ => program ops) s) :
    Completes s := by
  by_cases done : (s 0).code = .done
  · exact .done done
  obtain ⟨i,t,step,_⟩ := progress _ runs ⟨0,done⟩
  have same : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim _ _
  rw [same i] at step
  refine .more ⟨_,step⟩ ?_
  intro u move
  exact serial (.step runs 0 move (fun j diff => False.elim (diff (same j))))
termination_by sizeOf (s 0).code
decreasing_by exact smaller move

noncomputable def outcome (s : State 1) (rejected : Bool) : Serial.State :=
  open Classical in
  if Completes s then (if rejected then .finished else .running) else .internal

theorem dispatch (env : Serial.Environment) {ops : List Call} {s : State 1}
    (runs : Reaches (fun _ => program ops) s) (rejected : Bool) :
    Serial.targets env (Serial.decode (38,11)) (outcome s rejected) := by
  cases rejected <;> simp [outcome, serial runs, Serial.targets, Serial.decode]

-- The verifier rejects a second acquisition of the ledger as well
-- as both reverse edges.
example : verify (descending rank) [] [] (.acquire 3 (guardOnly 3 (.release 3 .done))) = false := by decide
example : verify (descending rank) [] [] (.acquire 2 (guardOnly 3 (.release 2 .done))) = false := by decide
example : verify (descending rank) [] [] (.acquire 0 (guardOnly 1 (.release 0 .done))) = false := by decide

#print axioms prepend
#print axioms admitted
#print axioms no_closed_wait
#print axioms progress
#print axioms serial
#print axioms dispatch

end Omega.Synchronization.Compiler.PageLedger
