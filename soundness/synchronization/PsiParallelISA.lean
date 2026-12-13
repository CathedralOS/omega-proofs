import PsiImage

namespace Omega.Synchronization.Parallel
open Omega.Synchronization.Psi

inductive Arch where
  | x64
  | arm64
  deriving DecidableEq, Repr

inductive OpKind where
  | set
  | clear
  | read
  deriving DecidableEq, Repr

def slot : OpKind → Nat
  | .set => 0
  | .clear => 1
  | .read => 2

def written (kind : OpKind) (old : Bool) : Bool :=
  match kind with
  | .set => true
  | .clear => false
  | .read => old

def primitive : Arch → OpKind → Bytes
  | .x64, .set => [0xf0, 0x0f, 0xba, 0x2f, 0, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]
  | .x64, .clear => [0xf0, 0x0f, 0xba, 0x37, 0, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]
  | .x64, .read => [0x31, 0xc0, 0xf0, 0x0f, 0xc1, 0x07, 0xc3, 0x90, 0x90, 0x90, 0x90, 0x90]
  | .arm64, .set => [0x21, 0, 0x80, 0x52, 0, 0x80, 0xe1, 0xb8, 0xc0, 3, 0x5f, 0xd6]
  | .arm64, .clear => [1, 0, 0x80, 0x52, 0, 0x80, 0xe1, 0xb8, 0xc0, 3, 0x5f, 0xd6]
  | .arm64, .read => [0, 0xfc, 0xdf, 0x88, 0xc0, 3, 0x5f, 0xd6, 0x1f, 0x20, 3, 0xd5]

def table (arch : Arch) : Bytes :=
  primitive arch .set ++ primitive arch .clear ++ primitive arch .read

theorem fetch (arch : Arch) (kind : OpKind) :
    ((table arch).drop (slot kind * 12)).take 12 = primitive arch kind := by
  cases arch <;> cases kind <;> rfl

-- Live 32-bit registers only. The aligned cell pointer in RDI or X0,
-- supported ISA extensions and valid caller return are ABI preconditions.
structure Scratch where
  value : BitVec 32
  w1 : BitVec 32
  cf : Bool

def word (b : Bool) : BitVec 32 := (BitVec.ofBool b).setWidth 32

structure Access where
  atStep : Nat
  before : BitVec 32
  after : BitVec 32
  writes : Bool

inductive Action where
  | localStep (rest : Bytes) (r : Scratch)
  | atomic (rest : Bytes) (r : Scratch) (after : BitVec 32) (writes : Bool)
  | ret (value : BitVec 32)

-- One instruction. A locked RMW, SWPAL or LDAR samples the cell once.
-- The atomic action publishes its update together with the register change.
def instruction (arch : Arch) (bytes : Bytes) (r : Scratch) (cell : BitVec 32) :
    Option Action :=
  match arch, bytes with
  | .x64, 0xf0 :: 0x0f :: 0xba :: 0x2f :: 0 :: rest =>
    some (.atomic rest { r with cf := cell.getLsbD 0 } (cell ||| 1) true)
  | .x64, 0xf0 :: 0x0f :: 0xba :: 0x37 :: 0 :: rest =>
    some (.atomic rest { r with cf := cell.getLsbD 0 } (cell &&& ~~~1) true)
  | .x64, 0x0f :: 0x92 :: 0xc0 :: rest =>
    let al := (BitVec.ofBool r.cf).setWidth 8
    some (.localStep rest { r with value := r.value.extractLsb' 8 24 ++ al })
  | .x64, 0x0f :: 0xb6 :: 0xc0 :: rest =>
    some (.localStep rest { r with value := (r.value.setWidth 8).setWidth 32 })
  | .x64, 0x31 :: 0xc0 :: rest =>
    some (.localStep rest { r with value := 0, cf := false })
  | .x64, 0xf0 :: 0x0f :: 0xc1 :: 0x07 :: rest =>
    some (.atomic rest { r with value := cell, cf := cell.uaddOverflow r.value }
      (cell + r.value) true)
  | .x64, 0xc3 :: _ => some (.ret r.value)
  | .arm64, 0x21 :: 0 :: 0x80 :: 0x52 :: rest =>
    some (.localStep rest { r with w1 := 1 })
  | .arm64, 1 :: 0 :: 0x80 :: 0x52 :: rest =>
    some (.localStep rest { r with w1 := 0 })
  | .arm64, 0 :: 0x80 :: 0xe1 :: 0xb8 :: rest =>
    some (.atomic rest { r with value := cell } r.w1 true)
  | .arm64, 0 :: 0xfc :: 0xdf :: 0x88 :: rest =>
    some (.atomic rest { r with value := cell } cell false)
  | .arm64, 0xc0 :: 3 :: 0x5f :: 0xd6 :: _ => some (.ret r.value)
  | _, _ => none

-- An arbitrary schedule supplies the value present at each instruction.
-- Only a memory event observes it. Exhaustion or an unknown opcode fails.
def execute (arch : Arch) (sample : Nat → Bool) :
    Nat → Nat → Bytes → Scratch → Option (List Access × BitVec 32)
  | 0, _, _, _ => none
  | fuel + 1, t, bytes, r =>
    match instruction arch bytes r (word (sample t)) with
    | none => none
    | some (.ret value) => some ([], value)
    | some (.localStep rest next) => execute arch sample fuel (t + 1) rest next
    | some (.atomic rest next after writes) => do
      let (events, value) ← execute arch sample fuel (t + 1) rest next
      return (⟨t, word (sample t), after, writes⟩ :: events, value)

def perform (arch : Arch) (kind : OpKind) (old : Bool) : Option (Bool × Bool) :=
  match execute arch (fun _ => old) 4 0 (primitive arch kind) ⟨0, 0, false⟩ with
  | some ([event], value) => some (value.getLsbD 0, event.after.getLsbD 0)
  | _ => none

theorem perform_exact (arch : Arch) (kind : OpKind) (old : Bool) :
    perform arch kind old = some (old, written kind old) := by
  cases arch <;> cases kind <;> cases old <;> rfl

-- Zero-based instruction at which the cell is observed.
def instant : Arch → OpKind → Nat
  | .x64, .read => 1
  | .x64, _ => 0
  | .arm64, .read => 0
  | .arm64, _ => 1

-- LOCK XADD of zero writes back the same value. LDAR only loads.
def writesCell : Arch → OpKind → Bool
  | .arm64, .read => false
  | _, _ => true

def expectedAccess (arch : Arch) (kind : OpKind) (old : Bool) : Access :=
  ⟨instant arch kind, word old, word (written kind old), writesCell arch kind⟩

private theorem movzx_setc (x : BitVec 32) (b : Bool) :
    ((x.extractLsb' 8 24 ++ (BitVec.ofBool b).setWidth 8).setWidth 8).setWidth 32 =
      word b := by
  rw [BitVec.setWidth_append]
  simp [word]

-- Exactly one cell access and a successful full-width ABI return, for
-- arbitrary initial scratch values and interference between instructions.
theorem linearization (arch : Arch) (kind : OpKind) (sample : Nat → Bool) (r : Scratch) :
    let old := sample (instant arch kind)
    execute arch sample 4 0 (primitive arch kind) r =
      some ([expectedAccess arch kind old], word old) := by
  cases arch <;> cases kind <;>
    simp only [execute, instruction, primitive, instant, expectedAccess, writesCell, written,
      movzx_setc, Option.bind_eq_bind, Option.bind_some, pure, Nat.zero_add]
  · cases sample 0 <;> rfl
  · cases sample 0 <;> rfl
  · cases sample 1 <;> rfl
  · rfl
  · rfl

theorem table_execution (arch : Arch) (kind : OpKind) (sample : Nat → Bool) (r : Scratch) :
    let old := sample (instant arch kind)
    execute arch sample 4 0 (((table arch).drop (slot kind * 12)).take 12) r =
      some ([expectedAccess arch kind old], word old) := by
  rw [fetch]
  exact linearization arch kind sample r

theorem interference (arch : Arch) (kind : OpKind) (a b : Nat → Bool) (r s : Scratch)
    (agrees : a (instant arch kind) = b (instant arch kind)) :
    execute arch a 4 0 (primitive arch kind) r = execute arch b 4 0 (primitive arch kind) s := by
  rw [linearization, linearization, agrees]

#print axioms fetch
#print axioms perform_exact
#print axioms linearization
#print axioms table_execution
#print axioms interference

end Omega.Synchronization.Parallel
