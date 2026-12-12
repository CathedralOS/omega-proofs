import PsiCoopBounds
import PsiCoopISA

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

structure Call where
  op : BitOp
  bit : Nat
  input : BitVec 32

abbrev Reply := BitVec 32 × Bool

-- A shared lock or signal update is one indivisible scheduling decision.
-- Control-only transfers need no access to either register.
def request (r : Regs) : Nested.Code → Option Call
  | .acquire x _ | .attempt x _ _ => some ⟨.set, x, r.locks⟩
  | .release x _ => some ⟨.clear, x, r.locks⟩
  | .publish x _ => some ⟨.set, x, r.signals⟩
  | .wait x _ => some ⟨.test, x, r.signals⟩
  | _ => none

def execute : Option Call → Option Reply
  | none => some (0, false)
  | some q => invoke q.op q.bit q.input

-- BTS returns the *old* lock bit in carry. A failed attempt transfers
-- control without taking ownership. A blocked acquire commits nothing.
def commit (t : Nested.Thread) (r : Regs) (d : Bool) (reply : Reply) :
    Option (Nested.Thread × Regs) :=
  let newLocks := { r with locks := reply.1 }
  match t.code with
  | .ret =>
    match t.stack with
    | [] => none
    | f :: fs =>
      if t.held.isEmpty then some (⟨f.held, t.sent, f.resume, fs⟩, r) else none
  | .acquire x k =>
    if !reply.2 then some ({ t with held := x :: t.held, code := k }, newLocks) else none
  | .release x k =>
    if t.held.contains x then some ({ t with held := t.held.erase x, code := k }, newLocks)
    else none
  | .publish x k =>
    some ({ t with sent := x :: t.sent, code := k }, { r with signals := reply.1 })
  | .wait _ k => if reply.2 then some ({ t with code := k }, r) else none
  | .attempt x yes no =>
    if !reply.2 then some ({ t with held := x :: t.held, code := yes }, newLocks)
    else some ({ t with code := no }, newLocks)
  | .callback id body k => some (Nested.enter t (.callback id) body k, r)
  | .irq x body k =>
    if d then some (Nested.enter t (.irq x) body k, r) else some ({ t with code := k }, r)

variable {n : Nat}

def step (s : Nested.State n) (r : Regs) (i : Fin n) (d : Bool) :=
  (execute (request r (s i).code)).bind (commit (s i) r d)

-- Equality of optional successors reflects refusals as well as advances.
theorem step_exact {s : Nested.State n} {r : Regs}
    (agree : Agrees s r) (ok : safeIds s) (i : Fin n) (d : Bool) :
    step s r i d =
      (Nested.next? s i d).map (fun t => (t, effect r (s i).code)) := by
  have bound := index_lt (ok i)
  cases code : (s i).code <;>
    simp only [code, index] at bound <;>
    have lt := Nat.lt_trans bound (by decide : 16 < 32)
  all_goals
    simp [step, commit, Nested.next?, Nested.step, code, request, execute, effect,
      invoke_exact _ _ _ lt, result, agree.1, agree.2]
  all_goals split <;> simp_all
  all_goals split <;> rfl

#print axioms step_exact

end Omega.Synchronization.Coop
