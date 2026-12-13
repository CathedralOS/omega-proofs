import PsiParallelMemory
import PsiCoopBounds

namespace Omega.Synchronization.Parallel
open Omega.Synchronization.Psi Omega.Synchronization.X64

structure Request where
  kind : OpKind
  addr : Nat

-- Addresses 0 and 16 are reserved. Only the active frame may release.
def request (t : Nested.Thread) : Option Request :=
  match t.code with
  | .acquire x _ | .attempt x _ _ => some ⟨.set, x⟩
  | .release x _ => if t.held.contains x then some ⟨.clear, x⟩ else none
  | .publish x _ => some ⟨.set, 16 + x⟩
  | .wait x _ => some ⟨.read, 16 + x⟩
  | _ => none

def valid (q : Request) : Prop :=
  (1 ≤ q.addr ∧ q.addr ≤ 15 ∧ (q.kind = .set ∨ q.kind = .clear)) ∨
  (17 ≤ q.addr ∧ q.addr ≤ 31 ∧ (q.kind = .set ∨ q.kind = .read))

theorem valid_request {t : Nested.Thread} {q : Request} (ok : Coop.Sized t)
    (issued : request t = some q) : valid q := by
  have ids := ok.1
  cases code : t.code <;> simp [code, request, Nested.validIds] at issued ids
  all_goals (try split at issued)
  all_goals simp_all [valid] <;> grind

-- The return bit belongs to the atomic access, even if a worker is
-- descheduled before its private continuation consumes the return.
def respond (t : Nested.Thread) (d old : Bool) :=
  Nested.step t (fun _ => !old) (fun _ => old) d

def observed (m : Cells) (t : Nested.Thread) : Bool :=
  match request t with
  | none => false
  | some q => m q.addr

def changed (m : Cells) (t : Nested.Thread) : Cells :=
  match request t with
  | none => m
  | some q => replace m q.addr (written q.kind (m q.addr))

def Matches (m : Cells) (r : Regs) : Prop :=
  ∀ x, x < 16 → m x = r.locks.getLsbD x ∧ m (16+x) = r.signals.getLsbD x

variable {n : Nat} {s : Nested.State n} {r : Regs} {m : Cells}
variable {t u : Nested.Thread} {d : Bool}

theorem response_exact (agree : Coop.Agrees s r) (same : Matches m r)
    (ok : Coop.safeIds s) (i : Fin n) (d : Bool) :
    respond (s i) d (observed m (s i)) = Nested.next? s i d := by
  have ix := Coop.index_lt (ok i)
  obtain ⟨locks, signals⟩ := same _ ix
  rw [agree.1] at locks
  rw [agree.2] at signals
  cases code : (s i).code <;>
    simp only [code, Coop.index] at locks signals <;>
    simp [respond, observed, request, Nested.next?, Nested.step, code, locks, signals]

private theorem set_bit (v : BitVec 32) {x y : Nat} (lt : x < 16) :
    (setBit v x).getLsbD y = (decide (x = y) || v.getLsbD y) := by
  simp [setBit, BitVec.getLsbD_shiftLeft]
  grind

private theorem clear_bit (v : BitVec 32) {x y : Nat} (_lt : x < 16) (small : y < 16) :
    (clearBit v x).getLsbD y = (!decide (x = y) && v.getLsbD y) := by
  simp [clearBit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, Bool.and_comm]
  grind

theorem changed_exact (same : Matches m r) (ok : Coop.Sized t)
    (ran : respond t d (observed m t) = some u) :
    Matches (changed m t) (Coop.effect r t.code) := by
  have bound := Coop.index_lt ok
  intro y small
  obtain ⟨lock, sig⟩ := same y small
  cases code : t.code <;> simp only [code, Coop.index] at bound
  case release x k =>
    have held : x ∈ t.held := by
      simp [respond, Nested.step, code] at ran
      exact ran.1
    simp [changed, request, code, held, replace, written, Coop.effect, clear_bit _ bound small]
    grind
  all_goals
    simp [changed, request, code, replace, written, Coop.effect, set_bit _ bound, lock, sig]
  all_goals grind


-- A worker may spin while another holds a lock. Even the failing BTS
-- executes, but when the prior bit is one it leaves the same value.
theorem refusal_stable (blocked : respond t d (observed m t) = none) :
    changed m t = m := by
  cases code : t.code <;>
    simp [respond, Nested.step, observed, request, code, changed, written] at blocked ⊢
  case release => simp [blocked]
  all_goals funext x
  all_goals grind [replace]

def access (arch : Arch) (mem : Memory n) (i : Fin n) (t : Nested.Thread) :
    Option (Bool × Memory n) :=
  match request t with
  | none => some (false, mem)
  | some q => atomic arch mem i q.kind q.addr

theorem access_exact (arch : Arch) (mem : Memory n) (i : Fin n) (t : Nested.Thread) :
    ∃ after, access arch mem i t = some (observed mem.cells t, after) ∧
      after.cells = changed mem.cells t := by
  unfold access observed changed
  cases request t with
  | none => exact ⟨mem, rfl, rfl⟩
  | some q => exact atomic_exact arch mem i q.kind q.addr

#print axioms valid_request
#print axioms response_exact
#print axioms changed_exact
#print axioms refusal_stable
#print axioms access_exact

end Omega.Synchronization.Parallel
