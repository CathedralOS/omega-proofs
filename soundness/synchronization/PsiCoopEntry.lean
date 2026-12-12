import PsiCoopDriver

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

-- Before a return, the single worker in the primitive can always
-- advance. Other workers cannot observe its scratch registers.
theorem primitive_safe {n : Nat} {env a} {s : Nested.State n} {r i q}
    (path : Reachable env a s r) (issued : request r (s i).code = some q)
    (abi : AbiRegs) (arg : abi.edi = q.input) {k m}
    (atPC : microRun k (.run ((a.linked.drop (slot q.op q.bit * 13)).take 13) abi) = some m) :
    ¬ InternalDeadlock s r ∧
    ((k = 5 ∧ m = abiOutput (result q.op q.bit q.input)) ∨
     (k < 5 ∧ ∃ next, microStep m = some next)) := by
  obtain ⟨lt, _, bytes, _⟩ := linked_call path issued
  rw [bytes] at atPC
  have progress := primitive_progress _ _ _ (by omega) atPC
  rw [arg] at progress
  exact ⟨deadlock_free path, progress⟩

-- Independent of how the IO implementation produced this particular
-- reply, every committed successor satisfies the native invariant.
theorem commit_safe {n : Nat} {a} {s : Nested.State n} {r i d answer t r'}
    (path : Reachable .arbitrary a s r)
    (ok : checked s r i d answer = some (t, r')) :
    Reachable .arbitrary a (Nested.update s i t) r' ∧
    fuel (Nested.update s i t) < fuel s ∧ ¬ InternalDeadlock (Nested.update s i t) r' := by
  have ran := (checked_exact.mp ok).2
  have next := Reachable.advance path (d := d) trivial ran
  exact ⟨next, shorter path ran, deadlock_free next⟩

-- One byte per optional preference. Bits 0..3 select a worker and bit
-- 4 requests interrupt delivery. Unknown bits or absent workers fail.
def parseHint (count : Nat) (b : UInt8) : Option Hint := do
  guard (b.toNat < 32 ∧ b.toNat % 16 < count)
  return ⟨b.toNat % 16, decide (16 ≤ b.toNat)⟩

def parseHints (count : Nat) (raw : Bytes) : Option (List Hint) := do
  guard (raw.length ≤ 1024)
  raw.mapM (parseHint count)

def launch (a : Artifact) (raw : Bytes) : Option (V3.Kernel × List Hint) := do
  let k ← start a
  let prefs ← parseHints k.count raw
  return (k, prefs)

theorem launch_exact {a : Artifact} {raw k prefs} :
    launch a raw = some (k, prefs) ↔ Certified a k ∧ parseHints k.count raw = some prefs := by
  constructor
  · intro h
    obtain ⟨_, opened, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hints, eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    exact ⟨start_exact.mp opened, hints⟩
  · rintro ⟨cert, hints⟩
    simp [launch, start_exact.mpr cert, hints]

def run {M : Type → Type} [Monad M] (call : Option Call → M (Option Reply))
    (a : Artifact) (raw : Bytes) : M (Option Regs) := do
  let some (k, hints) := launch a raw | return none
  let s := Nested.initial k.program
  let done ← drive call (fuel s) hints s ⟨0, 0⟩
  return done.map Prod.snd

theorem run_safe {a : Artifact} {raw v} {call : Option Call → Option Reply}
    (completed : run (M := Id) call a raw = some v) :
    Admitted a ∧ ∃ (n : Nat) (s : Nested.State n),
      Reachable .arbitrary a s v ∧ ¬ InternalDeadlock s v ∧
      (∀ i, Nested.finished (s i) = true) := by
  unfold run at completed
  split at completed
  · rename_i k hints opened
    have initial := Reachable.launch (env := .arbitrary)
      (start_exact.mpr (launch_exact.mp opened).1)
    obtain ⟨⟨s, r⟩, driven, rfl⟩ := Option.map_eq_some_iff.mp completed
    obtain ⟨path, done⟩ := drive_safe _ _ _ initial driven
    exact ⟨(execution_admitted path).1, _, s, path, deadlock_free path, done⟩
  · contradiction

theorem run_iff (a : Artifact) (raw : Bytes) :
    (∃ v, run (M := Id) execute a raw = some v) ↔
      ∃ k prefs, Certified a k ∧ parseHints k.count raw = some prefs := by
  constructor
  · rintro ⟨_, done⟩
    unfold run at done
    split at done
    · rename_i k hints opened
      exact ⟨k, hints, launch_exact.mp opened⟩
    · contradiction
  · rintro ⟨k, hints, cert, parsed⟩
    have path := Reachable.launch (env := .arbitrary) (start_exact.mpr cert)
    obtain ⟨s, v, done⟩ := drive_complete _ hints path (Nat.le_refl _)
    refine ⟨v, ?_⟩
    rw [run, launch_exact.mpr ⟨cert, parsed⟩]
    exact Option.map_eq_some_iff.mpr ⟨(s, v), done, rfl⟩

#print axioms primitive_safe
#print axioms commit_safe
#print axioms launch_exact
#print axioms run_safe
#print axioms run_iff

end Omega.Synchronization.Coop
