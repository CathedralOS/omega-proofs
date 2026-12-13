import PsiGuardResidual
import PsiGuardInventory
import PsiIsolation
import PsiCompilerSafety
import PsiSelfProjection

namespace Omega.Synchronization.Compiler
open Psi

-- The count is a one-based inclusive live prefix. Flags, plans, masks
-- and exact progress snapshots never hide an instruction from this scan.
def ordinary (tag : Nat → UInt8) : Nat → Bool
  | 0 => true
  | i+1 =>
    if i+1 ≥ 1024 then false
    else if 170 ≤ tag (i+1) ∧ tag (i+1) ≤ 176 then false
    else ordinary tag i

theorem ordinary_exact (tag : Nat → UInt8) (n : Nat) :
    ordinary tag n = true ↔ n < 1024 ∧
      ∀ i, 1 ≤ i → i ≤ n → ¬ (170 ≤ tag i ∧ tag i ≤ 176) := by
  induction n with
  | zero => exact ⟨fun _ => ⟨by decide, fun i lo hi => by omega⟩, fun _ => rfl⟩
  | succ n ih =>
    rw [ordinary]
    split
    · simp; omega
    split
    · exact ⟨by simp, fun h => False.elim (h.2 (n+1) (by omega) (Nat.le_refl _) (by assumption))⟩
    rw [ih]
    constructor
    · rintro ⟨_, safe⟩
      refine ⟨by omega, fun i lo hi => ?_⟩
      by_cases last : i = n+1
      · subst i; assumption
      exact safe i lo (by omega)
    · exact fun h => ⟨by omega, fun i lo hi => h.2 i lo (by omega)⟩

-- Only these categories have an existing route for downstream checks.
-- The screen alone does not discharge progress or provider obligations.
def routed (n : Nat) : Bool :=
  n == 0 || n == 38 || (n >= 71 && n <= 76) || (n >= 121 && n <= 126) || n == 135

theorem routed_exact {n : Nat} : routed n ≠ false ↔
    n = 0 ∨ n = 38 ∨ 71 ≤ n ∧ n ≤ 76 ∨ 121 ≤ n ∧ n ≤ 126 ∨ n = 135 := by
  simp [routed, ge_iff_le]
  omega

theorem restricted {n : Nat} (ok : routed n ≠ false) :
    n ≠ 111 ∧ n ≠ 138 ∧ ¬ (140 ≤ n ∧ n ≤ 157) ∧ n < 170 := by
  have := routed_exact.mp ok
  omega

-- The integrated guard calls the self-host classifier at each live slot.
-- This extra check is independent of whether the old worker gate would pass.
def screen (tag : Nat → UInt8) (imm : Nat → UInt64) : Nat → Bool
  | 0 => true
  | i+1 =>
    if i+1 ≥ 1024 then false
    else if 170 ≤ tag (i+1) ∧ tag (i+1) ≤ 176 then false
    else if routed (SelfProjection.expected (SelfProjection.compilerInput (tag (i+1)) (imm (i+1)))) = false then false
    else screen tag imm i

theorem screen_exact (tag : Nat → UInt8) (imm : Nat → UInt64) (n : Nat) :
    screen tag imm n = true ↔ ordinary tag n = true ∧
      ∀ i, 1 ≤ i → i ≤ n → routed (SelfProjection.expected (SelfProjection.compilerInput (tag i) (imm i))) ≠ false := by
  induction n with
  | zero => exact ⟨fun _ => ⟨rfl, fun i lo hi => by omega⟩, fun _ => rfl⟩
  | succ n ih =>
    rw [screen, ordinary]
    split
    · simp
    split
    · simp
    split
    · exact ⟨by simp, fun h => False.elim (h.2 (n+1) (by omega) (Nat.le_refl _) (by assumption))⟩
    rw [ih]
    constructor
    · rintro ⟨old, known⟩
      refine ⟨old, fun i lo hi => ?_⟩
      by_cases last : i = n+1
      · subst i; assumption
      exact known i lo (by omega)
    · exact fun h => ⟨h.1, fun i lo hi => h.2 i lo (by omega)⟩

-- Other conditions in the target and body verdicts are unconstrained.
def target (tag : Nat → UInt8) (imm : Nat → UInt64) (count : UInt64) (other : Bool) : Bool :=
  screen tag imm count.toNat && other

theorem target_exclusion {tag imm count other} (accepted : target tag imm count other = true)
    (i : Nat) (live : 1 ≤ i ∧ i ≤ count.toNat) :
    ¬ (170 ≤ tag i ∧ tag i ≤ 176) := by
  have prior := ((screen_exact tag imm _).mp (Bool.and_eq_true _ _ |>.mp accepted).1).1
  exact ((ordinary_exact tag _).mp prior).2 i live.1 live.2

theorem target_routed {p : SelfProjection.Projection} (review : SelfProjection.review p = true)
    {tag imm count other} (accepted : target tag imm count other = true)
    (i : Nat) (live : 1 ≤ i ∧ i ≤ count.toNat) :
    routed (SelfProjection.project p (SelfProjection.compilerInput (tag i) (imm i))) ≠ false := by
  rw [SelfProjection.agrees review]
  exact ((screen_exact tag imm _).mp (Bool.and_eq_true _ _ |>.mp accepted).1).2 i live.1 live.2

theorem target_effect {p : SelfProjection.Projection} (review : SelfProjection.review p = true)
    {tag imm count other} (accepted : target tag imm count other = true)
    (i : Nat) (live : 1 ≤ i ∧ i ≤ count.toNat) :
    SelfProjection.project p (SelfProjection.compilerInput (tag i) (imm i)) ≠ 255 := by
  have := (restricted (target_routed review accepted i live)).2.2.2
  omega

#print axioms routed_exact
#print axioms restricted
#print axioms target_routed
theorem target_known {p : SelfProjection.Projection} (review : SelfProjection.review p = true)
    {tag imm count other} (accepted : target tag imm count other = true)
    (i : Nat) (live : 1 ≤ i ∧ i ≤ count.toNat) :
    SelfProjection.project p (.op (tag i)) ≠ 255 := by
  have h := target_effect review accepted i live
  rw [SelfProjection.agrees review] at h ⊢
  unfold SelfProjection.compilerInput at h
  split at h
  next eq => rw [eq]; decide
  split at h
  next eq => rw [eq]; decide
  exact h

#print axioms target_effect
#print axioms screen_exact
#print axioms target_known
#print axioms ordinary_exact
#print axioms target_exclusion


theorem file_isolation {p : OmegaProgram} {e : Compiler.Executable}
    (ok : CompilesSuccessfully p e) :
    ¬ V3.RustHeader e.file ∧ ∀ m, ¬ V3.RawHeader e.file m := by
  obtain ⟨_, a, loaded, _⟩ := compilation_admitted ok
  obtain ⟨_, _, _, _, _, same, _⟩ := load_exact loaded
  rw [same]
  simp [V3.RustHeader, V3.RawHeader, envelope]

#print axioms file_isolation

-- Every raw route passes through ordinary_execution. The original gate
-- projects the first four clauses. The final clause reads the live arrays
-- again, without consulting mutable counters or a precomputed verdict.
open SelfProjection

-- Opcode 126 has a constant-success evaluator in the saved interpreter.
-- Its reporting category is also used for other hardware operations.
def wirePermission (input : Input) (category : Nat) : Bool :=
  match input with
  | .instruction op _ => op == 126 || routed category
  | _ => routed category

theorem hardware_exact {op sel} :
    wirePermission (.instruction op sel) 141 = true ↔ op = 126 := by
  simp [wirePermission, routed]

#print axioms hardware_exact

def reviewedPrefix (p : Projection) (input : Nat → Input) : Nat → Bool
  | 0 => true
  | n+1 => if wirePermission (input (n+1)) (project p (input (n+1))) = false then false else reviewedPrefix p input n

theorem reviewed_exact {p : Projection} (ok : review p = true) (input : Nat → Input) (n : Nat) :
    reviewedPrefix p input n = true ↔ ∀ i, 1 ≤ i → i ≤ n → wirePermission (input i) (expected (input i)) ≠ false := by
  induction n with
  | zero => simp [reviewedPrefix]; intros; omega
  | succ n ih =>
    rw [reviewedPrefix, agrees ok]
    split
    · exact ⟨by simp, fun h => False.elim (h (n+1) (by omega) (Nat.le_refl _) (by assumption))⟩
    rw [ih]
    constructor
    · intro known i lo hi
      by_cases last : i = n+1
      · subst i; assumption
      exact known i lo (by omega)
    · exact fun h i lo hi => h i lo (by omega)

structure WireFields where
  immediate : Nat → UInt64
  term : Nat → UInt8

def wireOp (m : RawGuard.Module) (w : WireFields) (i : Nat) : Input :=
  .instruction (m.tag i) (selector (m.tag i) (w.immediate i))

def wireGate (p : Projection) (g : GuardSource.Program) (m : RawGuard.Module) (w : WireFields)
    (aux build observes analysis : Bool) (i : Nat) (r : GuardResidual.Route) : Bool :=
  GuardResidual.delegated g m aux build observes analysis i r.gate &&
  reviewedPrefix p (wireOp m w) m.ops.toNat &&
  reviewedPrefix p (fun j => .ending (w.term j)) m.blocks.toNat

theorem wire_routed {p : Projection} (ok : review p = true)
    {src : GuardSource.Sources} {g : GuardSource.Program} (guarded : GuardSource.check src = some g)
    {m w aux build observes analysis i r}
    (passed : wireGate p g m w aux build observes analysis i r = true) :
    (∀ j, 1 ≤ j → j ≤ m.ops.toNat → m.tag j ∈ g.tags ∧ RawGuard.sync (m.tag j) = false ∧
      wirePermission (wireOp m w j) (expected (wireOp m w j)) ≠ false) ∧
    (∀ j, 1 ≤ j → j ≤ m.blocks.toNat → routed (terminator (w.term j).toNat) ≠ false) := by
  simp only [wireGate, Bool.and_eq_true] at passed
  refine ⟨?_, (reviewed_exact ok _ _).mp passed.2⟩
  intro j lo hi
  obtain ⟨valid, normal⟩ := GuardResidual.gate_clear (r := r) guarded passed.1.1 lo hi
  exact ⟨valid, normal, (reviewed_exact ok _ _).mp passed.1.2 j lo hi⟩

theorem wire_known {p : Projection} (ok : review p = true)
    {src : GuardSource.Sources} {g : GuardSource.Program} (guarded : GuardSource.check src = some g)
    {m w aux build observes analysis i r}
    (passed : wireGate p g m w aux build observes analysis i r = true) :
    (∀ j, 1 ≤ j → j ≤ m.ops.toNat → m.tag j ∈ g.tags ∧ RawGuard.sync (m.tag j) = false ∧
      expected (wireOp m w j) ≠ 255) ∧
    (∀ j, 1 ≤ j → j ≤ m.blocks.toNat → terminator (w.term j).toNat ≠ 255) := by
  obtain ⟨ops, terms⟩ := wire_routed ok guarded passed
  constructor
  · intro j lo hi
    obtain ⟨valid, normal, effect⟩ := ops j lo hi
    refine ⟨valid, normal, ?_⟩
    by_cases obs : m.tag j = 126
    · unfold wireOp
      rw [obs]
      exact of_decide_eq_true rfl
    have h : routed (expected (wireOp m w j)) ≠ false := by
      simpa only [wireOp, wirePermission, beq_eq_false_iff_ne.mpr obs, Bool.false_or] using effect
    have := (restricted h).2.2.2
    omega
  · intro j lo hi
    have := (restricted (terms j lo hi)).2.2.2
    omega

#print axioms wire_routed
#print axioms reviewed_exact
#print axioms wire_known
end Omega.Synchronization.Compiler
