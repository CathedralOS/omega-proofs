import PsiX86Registers

namespace Omega.Synchronization.Coop
open Omega.Synchronization.Psi Omega.Synchronization.X64

inductive BitOp where
  | test
  | set
  | clear
  deriving DecidableEq, Repr

def primitive (op : BitOp) (i : Nat) : Bytes :=
  let modrm : UInt8 := match op with
    | .test => 0xe0
    | .set => 0xe8
    | .clear => 0xf0
  [0x89, 0xf8, 0x0f, 0xba, modrm, i.toUInt8,
   0x0f, 0x92, 0xc2, 0x0f, 0xb6, 0xd2, 0xc3]

def result (op : BitOp) (i : Nat) (v : BitVec 32) : BitVec 32 × Bool :=
  let new := match op with
    | .test => v
    | .set => setBit v i
    | .clear => clearBit v i
  (new, v.getLsbD i)

-- SysV integer argument in EDI. Only CF and these registers are live.
-- The initial scratch registers and carry are unconstrained.
structure AbiRegs where
  rax : BitVec 64
  rdx : BitVec 64
  edi : BitVec 32
  cf : Bool

inductive Micro where
  | run (remaining : Bytes) (r : AbiRegs)
  | returned (rax rdx : BitVec 64)

-- Fetch at the head of the remaining instruction bytes. SETC preserves
-- the upper 56 bits of RDX. MOVZX then overwrites the whole register.
-- RET ends the call at the ABI boundary, assuming a valid caller stack.
def microStep : Micro → Option Micro
  | .returned .. => none
  | .run bytes r =>
    match bytes with
    | 0x89 :: 0xf8 :: rest =>
      some (.run rest { r with rax := r.edi.setWidth 64 })
    | 0x0f :: 0xba :: modrm :: imm :: rest =>
      let i := imm.toNat % 32
      let eax := r.rax.setWidth 32
      let cf := eax.getLsbD i
      match modrm with
      | 0xe0 => some (.run rest { r with cf })
      | 0xe8 => some (.run rest { r with cf, rax := (setBit eax i).setWidth 64 })
      | 0xf0 => some (.run rest { r with cf, rax := (clearBit eax i).setWidth 64 })
      | _ => none
    | 0x0f :: 0x92 :: 0xc2 :: rest =>
      let dl := (BitVec.ofBool r.cf).setWidth 8
      some (.run rest { r with rdx := r.rdx.extractLsb' 8 56 ++ dl })
    | 0x0f :: 0xb6 :: 0xd2 :: rest =>
      some (.run rest { r with rdx := (r.rdx.setWidth 8).setWidth 64 })
    | 0xc3 :: _ => some (.returned r.rax r.rdx)
    | _ => none

def microRun : Nat → Micro → Option Micro
  | 0, s => some s
  | n + 1, s => microStep s >>= microRun n

def invoke (op : BitOp) (i : Nat) (v : BitVec 32) : Option (BitVec 32 × Bool) :=
  match microRun 5 (.run (primitive op i) ⟨0, 0, v, false⟩) with
  | some (.returned rax rdx) => some (rax.setWidth 32, rdx.getLsbD 0)
  | _ => none

def abiOutput (r : BitVec 32 × Bool) : Micro :=
  .returned (r.1.setWidth 64) ((BitVec.ofBool r.2).setWidth 64)

private theorem immediate (i : Nat) (lt : i < 32) : i.toUInt8.toNat % 32 = i := by
  change i % 256 % 32 = i
  rw [Nat.mod_eq_of_lt (Nat.lt_trans lt (show 32 < 256 by decide)), Nat.mod_eq_of_lt lt]

private theorem movzx_after_setc (x : BitVec 64) (cf : Bool) :
    ((x.extractLsb' 8 56 ++ (BitVec.ofBool cf).setWidth 8).setWidth 8).setWidth 64 =
      (BitVec.ofBool cf).setWidth 64 := by
  rw [BitVec.setWidth_append]
  simp

theorem primitive_abi (op : BitOp) (i : Nat) (r : AbiRegs) (lt : i < 32) :
    microRun 5 (.run (primitive op i) r) = some (abiOutput (result op i r.edi)) := by
  cases op <;> simp only [microRun, microStep, primitive, result, abiOutput, immediate i lt,
    Option.bind_some, Option.bind_eq_bind, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_eq, movzx_after_setc]

theorem invoke_exact (op : BitOp) (i : Nat) (v : BitVec 32) (lt : i < 32) :
    invoke op i v = some (result op i v) := by
  rw [invoke, primitive_abi op i _ lt]
  simp [abiOutput]

-- A successful prefix cannot run past RET. Its unique suffix has the
-- exact remaining number of instructions and the same complete ABI result.
private theorem suffix_run {start s : Micro} {rax rdx : BitVec 64} {n k : Nat}
    (done : microRun n start = some (.returned rax rdx))
    (path : microRun k start = some s) :
    k ≤ n ∧ microRun (n - k) s = some (.returned rax rdx) := by
  induction k generalizing start n with
  | zero =>
    have eq : start = s := Option.some.inj path
    exact ⟨Nat.zero_le n, eq ▸ done⟩
  | succ k ih =>
    obtain ⟨next, step, rest⟩ := Option.bind_eq_some_iff.mp path
    cases n with
    | zero =>
      have eq : start = .returned rax rdx := Option.some.inj done
      rw [eq, microStep] at step
      contradiction
    | succ n =>
      rw [microRun, step, Option.bind_eq_bind, Option.bind_some] at done
      obtain ⟨le, suffix⟩ := ih done rest
      exact ⟨Nat.succ_le_succ le, by rw [Nat.succ_sub_succ_eq_sub]; exact suffix⟩

theorem primitive_suffix (op : BitOp) (i : Nat) (r : AbiRegs) (lt : i < 32)
    {k : Nat} {s : Micro} (path : microRun k (.run (primitive op i) r) = some s) :
    k ≤ 5 ∧ microRun (5 - k) s = some (abiOutput (result op i r.edi)) :=
  suffix_run (primitive_abi op i r lt) path

theorem primitive_progress (op : BitOp) (i : Nat) (r : AbiRegs) (lt : i < 32)
    {k : Nat} {s : Micro} (path : microRun k (.run (primitive op i) r) = some s) :
    (k = 5 ∧ s = abiOutput (result op i r.edi)) ∨
    (k < 5 ∧ ∃ next, microStep s = some next) := by
  obtain ⟨le, suffix⟩ := primitive_suffix op i r lt path
  rcases Nat.eq_or_lt_of_le le with eq | before
  · subst k
    exact Or.inl ⟨rfl, Option.some.inj suffix⟩
  · refine Or.inr ⟨before, ?_⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt before))
    rw [hn, microRun] at suffix
    obtain ⟨next, step, _⟩ := Option.bind_eq_some_iff.mp suffix
    exact ⟨next, step⟩

#print axioms primitive_abi
#print axioms invoke_exact
#print axioms primitive_suffix
#print axioms primitive_progress
end Omega.Synchronization.Coop
