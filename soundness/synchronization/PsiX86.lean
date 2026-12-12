import PsiX86Registers

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

-- Zipper at RIP. 'past' is the reversed consumed prefix, 'bytes' starts
-- at the next instruction. Only the live low halves and CF are observable.
inductive CPU where
  | run (past bytes : Bytes) (r : Regs) (cf : Bool) (edi : BitVec 32)
  | exited

-- The Bool records a taken back edge. A retry is a real successor, even
-- though it cannot make synchronization progress on this single CPU.
def tick : CPU → Option (Bool × CPU)
  | .exited => none
  | .run past bytes r cf edi =>
    let go := fun (n : Nat) regs carry arg =>
      some (false, CPU.run ((bytes.take n).reverse ++ past) (bytes.drop n) regs carry arg)
    let retry := fun (_ : Unit) =>
      if past.length < 4 then none else
      some (true, CPU.run (past.drop 4) ((past.take 4).reverse ++ bytes) r cf edi)
    match bytes with
    | 0x31 :: 0xc0 :: _ => go 2 { r with locks := 0 } false edi
    | 0x31 :: 0xd2 :: _ => go 2 { r with signals := 0 } false edi
    | 0x0f :: 0xba :: modrm :: imm :: _ =>
      let i := imm.toNat % 32
      let a := r.locks.getLsbD i
      let d := r.signals.getLsbD i
      match modrm with
      | 0xe0 => go 4 r a edi
      | 0xe2 => go 4 r d edi
      | 0xe8 => go 4 { r with locks := setBit r.locks i } a edi
      | 0xf0 => go 4 { r with locks := clearBit r.locks i } a edi
      | 0xea => go 4 { r with signals := setBit r.signals i } d edi
      | _ => none
    | 0x72 :: 0xfa :: _ => if cf then retry () else go 2 r cf edi
    | 0x73 :: 0xfa :: _ => if cf then go 2 r cf edi else retry ()
    | 0xb8 :: 60 :: 0 :: 0 :: 0 :: _ => go 5 { r with locks := 60 } cf edi
    | 0x31 :: 0xff :: _ => go 2 r false 0
    | 0x0f :: 0x05 :: _ => if r.locks = 60 ∧ edi = 0 then some (false, .exited) else none
    | _ => none

-- Count both undecodable instructions and a worker whose only transition
-- is a retry as failures. Successful exit is terminal.
def InternalDeadlock (s : CPU) : Prop :=
  s ≠ .exited ∧ ¬ ∃ t, tick s = some (false, t)

def block : Op → Bytes
  | .acquire i => [0x0f, 0xba, 0xe0, i.toUInt8, 0x72, 0xfa, 0x0f, 0xba, 0xe8, i.toUInt8]
  | .release i => [0x0f, 0xba, 0xe0, i.toUInt8, 0x73, 0xfa, 0x0f, 0xba, 0xf0, i.toUInt8]
  | .publish i => [0x0f, 0xba, 0xea, i.toUInt8]
  | .wait i => [0x0f, 0xba, 0xe2, i.toUInt8, 0x73, 0xfa]

def prologue : Bytes := [0x31, 0xc0, 0x31, 0xd2]
def epilogue : Bytes := [0xb8, 60, 0, 0, 0, 0x31, 0xff, 0x0f, 0x05]
def body (row : List Op) := row.flatMap block ++ epilogue
def text (row : List Op) := prologue ++ body row

end Omega.Synchronization.X64
