import PsiCoopSafety

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

structure Hint where
  worker : Nat
  deliver : Bool

variable {n : Nat} {a : Artifact} {s : Nested.State n} {r : Regs}

-- A preference can never prevent an enabled worker from running.
def order (n preferred : Nat) : List (Fin n) :=
  if h : preferred < n then ⟨preferred, h⟩ :: List.finRange n else List.finRange n

def pick (s : Nested.State n) (r : Regs) (h : Hint) : Option (Fin n) :=
  (order n h.worker).find? fun i => (step s r i h.deliver).isSome

theorem selectable {i : Fin n} {d t r'}
    (ran : step s r i d = some (t, r')) : pick s r ⟨i.val, d⟩ = some i := by
  simp [pick, order, i.isLt, ran]

theorem fallback {env h} (path : Reachable env a s r)
    (noneReady : pick s r h = none) : ∀ i, Nested.finished (s i) = true := by
  intro i
  cases done : Nested.finished (s i) with
  | true => rfl
  | false =>
    obtain ⟨j, t, r', ran⟩ := enabled path h.deliver ⟨i, done⟩
    have mem : j ∈ order n h.worker := by unfold order; split <;> simp
    exact False.elim (List.find?_eq_none.mp noneReady j mem (by simp [ran]))

-- An absent or inconsistent ABI reply fails the whole run. In particular
-- a false carry cannot turn a failed try into successful acquisition.
def checked (s : Nested.State n) (r : Regs) (i : Fin n) (d : Bool)
    (reply : Option Reply) : Option (Nested.Thread × Regs) := do
  let answer ← reply
  guard (execute (request r (s i).code) = some answer)
  commit (s i) r d answer

theorem checked_exact {i : Fin n} {d reply t r'} :
    checked s r i d reply = some (t, r') ↔
    reply = execute (request r (s i).code) ∧ step s r i d = some (t, r') := by
  cases reply <;> cases calculated : execute (request r (s i).code) <;>
    simp [checked, step, calculated, guard, failure] <;> split <;> simp_all [eq_comm]

-- A request always points to the same bytes in the preflighted RX table
-- and has an in-bounds slot, even if the worker is currently blocked.
theorem linked_call {env i q} (path : Reachable env a s r)
    (call : request r (s i).code = some q) :
    q.bit < 16 ∧ slot q.op q.bit < 48 ∧
    (a.linked.drop (slot q.op q.bit * 13)).take 13 = primitive q.op q.bit ∧
    execute (some q) = some (result q.op q.bit q.input) := by
  have bound := index_lt ((refinement path).2.2.1 i)
  have lt : q.bit < 16 := by
    cases code : (s i).code <;> simp [request, index, code] at call bound <;>
      cases call <;> exact bound
  rw [(execution_admitted path).2.2.2]
  exact ⟨lt, slot_lt _ _ lt, fetch _ _ lt, invoke_exact _ _ _ (by omega)⟩

#print axioms selectable
#print axioms fallback
#print axioms checked_exact
#print axioms linked_call

end Omega.Synchronization.Coop
