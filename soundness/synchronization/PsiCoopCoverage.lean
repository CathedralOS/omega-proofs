import PsiCoopInterleave
import PsiCoopEntry

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

variable {n : Nat} {a : Artifact} {k : V3.Kernel}

def hint (d : Decision n) : Hint := ⟨d.1.val, d.2⟩
def byte (d : Decision n) : UInt8 := (d.1.val + if d.2 then 16 else 0).toUInt8

private theorem one (count : n ≤ 16) (d : Decision n) :
    parseHint n (byte d) = some (hint d) := by
  rcases d with ⟨i,d⟩
  have small : i.val < 16 := Nat.lt_of_lt_of_le i.isLt count
  have mod : (i.val + 16) % 16 = i.val := by omega
  cases d <;> simp [parseHint, byte, hint, guard, Nat.toUInt8, mod, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (show i.val < 256 by omega),
    Nat.mod_eq_of_lt (show i.val + 16 < 256 by omega), i.isLt,
    show i.val + 16 < 32 by omega, show i.val < 32 by omega, Nat.not_le.mpr small]

private theorem parse_all (count : n ≤ 16) (ds : List (Decision n))
    (short : ds.length ≤ 1024) :
    parseHints n (ds.map byte) = some (ds.map hint) := by
  have ok (choices : List (Decision n)) :
      (choices.map byte).mapM (parseHint n) = some (choices.map hint) := by
    induction choices with
    | nil => rfl
    | cons x xs ih => simp [one count, ih]
  simp [parseHints, guard, short, ok]

theorem initial_bound (cert : Certified a k) :
    fuel (Nested.initial k.program) ≤ 1024 := by
  obtain ⟨_, _, fmt, ⟨_, _, _, _, load⟩, _, count⟩ := cert
  simp only [V3.loadKernel, fmt] at load
  obtain ⟨rows, valid, rfl⟩ := Option.map_eq_some_iff.mp load
  have wf := (Nested.admit_exact.mp valid).2.1
  simp only [Nested.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at wf
  have total (ids : List (Fin rows.length)) :
      budget (Nested.initial (Nested.program rows)) ids ≤ ids.length * 64 := by
    induction ids with
    | nil => simp [budget]
    | cons i ids ih =>
      have size := (wf.2 _ (List.get_mem rows i)).1.2
      simp only [List.get_eq_getElem] at size
      simp [budget, weight, Nested.initial, Nested.program] at ih ⊢
      omega
  have max := total (List.finRange rows.length)
  rw [List.length_finRange] at max
  exact Nat.le_trans max (Nat.mul_le_mul_right 64 wf.1.2)

def guided (m : Machine n) (h : Hint) : Option (Machine n) := do
  let i ← pick m.1 m.2 h
  nativeAdvance m (i, h.deliver)

private theorem followed {s : Nested.State n} {r} (path : Reachable .arbitrary a s r)
    (ds : List (Decision n)) {m : Machine n}
    (ran : ds.foldlM nativeAdvance (s,r) = some m) :
    ds.length ≤ fuel s ∧ (ds.map hint).foldlM guided (s,r) = some m := by
  induction ds generalizing s r with
  | nil => exact ⟨Nat.zero_le _, ran⟩
  | cons d ds ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨_, next, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨t, r'⟩, go, rfl⟩ := Option.map_eq_some_iff.mp next
    have dec := shorter path go
    obtain ⟨le, valid⟩ := ih (.advance path trivial go) rest
    have chosen : guided (s,r) (hint d) = nativeAdvance (s,r) d := by
      simp [guided, hint, selectable go]
    rw [List.length_cons, List.map_cons, List.foldlM_cons, chosen, next]
    exact ⟨Nat.lt_of_le_of_lt le dec, valid⟩

-- Even the longest legal prefix can be requested through the host API.
-- No admitted interleaving is lost to the encoding or the fuel bound.
theorem coverage (cert : Certified a k) (ds : List (Decision k.count))
    {u : Nested.State k.count}
    (legal : ds.foldlM psiAdvance (Nested.initial k.program) = some u) :
    launch a (ds.map byte) = some (k, ds.map hint) ∧
    ∃ r, (ds.map hint).foldlM guided (Nested.initial k.program, ⟨0, 0⟩) = some (u,r) := by
  have path := Reachable.launch (env := .arbitrary) (start_exact.mpr cert)
  obtain ⟨⟨s,r⟩, ran, rfl⟩ := Option.map_eq_some_iff.mp ((all_interleavings ds path).trans legal)
  obtain ⟨le, exactRun⟩ := followed path ds ran
  exact ⟨launch_exact.mpr ⟨cert, parse_all cert.2.2.2.2.2 ds (Nat.le_trans le (initial_bound cert))⟩,
    r, exactRun⟩

#print axioms initial_bound
#print axioms coverage

end Omega.Synchronization.Coop
