import PsiX86
import PsiX86Source

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

-- EAX is reused for exit(0) only after the last lock was released.
inductive Matches (t : Psi.Thread) : CPU → Prop where
  | entry {r c a} : Matches t (.run [] (text t.code) r c a)
  | init {r a} : Matches t (.run [0xc0, 0x31] (0x31 :: 0xd2 :: body t.code) r false a)
  | active {past bytes r c a} (eq : view r = flags t) :
      Matches t (.run past bytes r c a)
  | leaving {past r c a} (done : finished t = true) :
      Matches t (.run past [0x31, 0xff, 0x0f, 0x05] r c a)
  | syscall {past r} (done : finished t = true) :
      Matches t (.run past [0x0f, 0x05] r false 0)
  | exit (done : finished t = true) : Matches t .exited

-- A finite forward simulation. At every machine instruction, either the
-- source stutters or exactly one frozen Psi transition is committed.
inductive Sim : CPU → Psi.Thread → Prop where
  | exit {t} (done : finished t = true) : Sim .exited t
  | next {s v t u} (same : Matches t s) (step : tick s = some (false, v))
      (move : t = u ∨ follows t u) (rest : Sim v u) : Sim s t

private theorem small (i : Nat) (h : i < 32) : i.toUInt8.toNat % 32 = i := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt (show i < 256 by omega), Nat.mod_eq_of_lt h]

private theorem simulate_block {op : Op} {t u : Psi.Thread} {r : Regs}
    (bound : operand op < 32) (ok : ready r op = true) (same : view r = flags t)
    (commit : follows t u) (past bytes : Bytes) (c : Bool) (a : BitVec 32)
    (cont : ∀ past' c', Sim (.run past' bytes (write r op) c' a) u) :
    Sim (.run past (block op ++ bytes) r c a) t := by
  cases op with
  | acquire i =>
    have idx := small i bound
    have cf : r.locks.getLsbD i = false := by simpa [ready] using ok
    refine .next (.active same) rfl (.inl rfl) ?_
    rw [idx, cf]
    refine .next (.active same) rfl (.inl rfl) ?_
    refine .next (.active same) rfl (.inr commit) ?_
    rw [idx]
    exact cont _ _
  | release i =>
    have idx := small i bound
    have cf : r.locks.getLsbD i = true := ok
    refine .next (.active same) rfl (.inl rfl) ?_
    rw [idx, cf]
    refine .next (.active same) rfl (.inl rfl) ?_
    refine .next (.active same) rfl (.inr commit) ?_
    rw [idx]
    exact cont _ _
  | publish i =>
    refine .next (.active same) rfl (.inr commit) ?_
    rw [small i bound]
    exact cont _ _
  | wait i =>
    have cf : r.signals.getLsbD i = true := ok
    refine .next (.active same) rfl (.inl rfl) ?_
    rw [small i bound, cf]
    refine .next (.active same) rfl (.inr commit) ?_
    exact cont _ _


-- On a refused operation BT and the following conditional branch return
-- to the very same PC and data registers. No reachability premise.
theorem blocked_retry {op : Op} {r : Regs} (bound : operand op < 32)
    (refused : ready r op = false) (past bytes : Bytes) (c : Bool) (a : BitVec 32) :
    let here := block op ++ bytes
    ∃ mid cf, tick (.run past here r c a) = some (false, mid) ∧
      tick mid = some (true, .run past here r cf a) := by
  cases op with
  | acquire i =>
    have cf : r.locks.getLsbD i = true := by simpa [ready] using refused
    refine ⟨_, true, rfl, ?_⟩
    rw [small i bound, cf]
    simp [tick, block]
  | release i =>
    have cf : r.locks.getLsbD i = false := refused
    refine ⟨_, false, rfl, ?_⟩
    rw [small i bound, cf]
    simp [tick, block]
  | wait i =>
    have cf : r.signals.getLsbD i = false := refused
    refine ⟨_, false, rfl, ?_⟩
    rw [small i bound, cf]
    simp [tick, block]
  | publish => contradiction

variable {p : V3.ProductionArtifact} {env : V3.AdmittedEnvironment}

theorem simulate_body (row : List Op) (bounds : ∀ op ∈ row, operand op < 32)
    {t : Psi.Thread} {r : Regs} (path : V3.ProductionReachable env p (snapshot t))
    (code : t.code = row) (same : view r = flags t)
    (past : Bytes) (c : Bool) (a : BitVec 32) :
    Sim (.run past (body row) r c a) t := by
  induction row generalizing past c t r with
  | nil =>
    have done := source_done path code
    refine .next (.active same) rfl (.inl rfl) ?_
    refine .next (.leaving done) rfl (.inl rfl) ?_
    exact .next (.syscall done) rfl (.inl rfl) (.exit done)
  | cons op tail ih =>
    have bound := bounds op (by simp)
    obtain ⟨ok, u, commit, advanced, _, tailCode, eq⟩ :=
      source_step path (source_unique path) code same bound
    rw [body, List.flatMap_cons, List.append_assoc]
    exact simulate_block bound ok same commit past (body tail) c a
      (ih (fun x hx => bounds x (by simp [hx])) advanced tailCode eq)

def first (row : List Op) : Psi.Thread := ⟨[], [], row⟩

theorem simulate {row : List Op}
    (path : V3.ProductionReachable env p (snapshot (first row)))
    (bounds : ∀ op ∈ row, operand op < 32) (r : Regs) (c : Bool) (a : BitVec 32) :
    Sim (.run [] (text row) r c a) (first row) := by
  refine .next .entry rfl (.inl rfl) ?_
  refine .next .init rfl (.inl rfl) ?_
  exact simulate_body row bounds path rfl zero_view _ _ a

#print axioms blocked_retry
#print axioms simulate

end Omega.Synchronization.X64
