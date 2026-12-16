import PsiCliProduct

namespace Omega.Synchronization.Compiler.CliNumeric
open ExitWire

-- Exact NumericPrimitive slots of the pinned Linux CLI. Distinct from
-- the receiver's ELF imports and from local workspace operations.
inductive Input where
  | float (wide : Bool)
  | integer (signed : Bool) (width : Nat)
  deriving DecidableEq

def fmt (wide : Bool) : Nat := if wide then 2 else 1

def Input.name : Input → String
  | .float w => if w then "f64" else "f32"
  | .integer s n => (if s then "i" else "u") ++ toString n

structure Op where
  name : String
  arg : Input
  wide : Bool
  arity : Nat
  -- The complete 24-byte canonical numeric intrinsic.
  encoding : List Nat

def cast (arg : Input) (w : Bool) : Op :=
  let src := match arg with
    | .float big => [fmt big,0,0]
    | .integer s width => [0,if s then 1 else 0,width]
  ⟨(if w then "F64" else "F32") ++ "::from_" ++ arg.name, arg,w,1,
    [4,0,0,0] ++ src ++ List.replicate 7 0 ++ [fmt w] ++ List.replicate 9 0⟩

def arithmetic (owner name : String) (w : Bool) (arity kind code : Nat) : Op :=
  ⟨owner ++ "::" ++ name,.float w,w,arity,
    [kind,code,if w then 1 else 0] ++ List.replicate 21 0⟩

private def directions := ["_toward_zero","_toward_positive","_toward_negative"]
private def binary := ["add","subtract","multiply","divide"]
private def formats := [false,true]
private def typeName (w : Bool) := if w then "F64" else "F32"

structure Slot where
  id : Nat
  offset : Nat
  op : Op

private def group (start pos stride : Nat) (ops : List Op) : List Slot :=
  ops.zipIdx.map fun (op,i) => ⟨start+i,pos+stride*i,op⟩

-- The gaps at 401, 404 and 461 never receive a numeric binding.
def slots : List Slot :=
  group 402 36514701 423 (formats.map fun w => cast (.float (!w)) w) ++
  group 405 36516228 389 ([true,false].flatMap fun s =>
    [8,16,32,64].flatMap fun n => formats.map fun w => cast (.integer s n) w) ++
  group 421 36522452 423 (formats.map fun w => arithmetic (typeName w) "square_root" w 1 0 2) ++
  group 423 36523298 423 (formats.flatMap fun w => directions.zipIdx.map fun (suffix,i) =>
    arithmetic (typeName w) ("square_root" ++ suffix) w 1 0 (23+i)) ++
  group 429 36525836 492 (formats.flatMap fun w => binary.zipIdx.map fun (name,i) =>
    arithmetic "Float" name w 2 1 i) ++
  group 437 36529772 492 (formats.flatMap fun w => binary.zipIdx.flatMap fun (name,i) =>
    directions.zipIdx.map fun (suffix,j) =>
      arithmetic (typeName w) (name ++ suffix) w 2 0 (11+3*i+j))

private def scalar : Input → Read Unit
  | .float w => do tag 3; tag (fmt w)
  | .integer s n => do tag 2; tag (if s then 1 else 2); need ((← word16) == n) "width"

private def readAt (spans : Identities) (s : Slot) : Read Unit := do
  let op := s.op
  need ((← word64) == s.id) "wrong numeric boundary"
  tag 1
  let c ← get
  digest
  let machine ← word32
  ident; ident; table ident
  let call ← word32
  let arg := "parameter(mutable(no),const(no),named(name(" ++ op.arg.name ++ ")))"
  let expected := ServiceWire.callName ("nominal(toolchain-owner,path(" ++ op.name ++ "))")
    (List.replicate op.arity arg)
  need ((← ServiceWire.nameAt spans call) == expected) "wrong numeric callable"
  ident
  let later ← get
  digest
  need (c.bytes.extract c.pos (c.pos+32) == c.bytes.extract later.pos (later.pos+32)) "schema"
  tag 0; tag 0; tag 0; emptyLists 1; tag 11; tag 1
  need (op.encoding.length == 24) "bad intrinsic width"
  for n in op.encoding do tag n
  need ((← word32) == call && (← word32) == machine) "numeric signature"
  tag 0; tag 0; tag 0; tag 1; tag 0
  need ((← count) == op.arity) "parameter order"
  for _ in [:op.arity] do tag 0
  need ((← count) == op.arity) "numeric parameters"
  for _ in [:op.arity] do scalar op.arg
  emptyLists 2
  tag 1; scalar (.float op.wide)

def matchesSlot (v : CliProduct.Layout) (b : ByteArray) (spans : Identities) (s : Slot) : Bool :=
  ((readAt spans s).run' ⟨b,s.offset + v.shift,b.size,spans.size⟩).isOk

def rows : Hosted.Link.Bindings := slots.map fun s => (2*s.id,6,0)

-- Check both directions, including extra methods, completions and duplicate
-- keys. The ordered capture comes from the installation's boundary map.
def selected (table : Hosted.Link.Bindings) : Hosted.Link.Bindings :=
  table.filter fun r => r.2.1 == 6 || (slots.map Slot.id).contains (r.1 / 2)

def check (v : CliProduct.Layout) (b : ByteArray) (spans : Identities) (table : Hosted.Link.Bindings) :=
  decide (selected table = rows) && slots.all (matchesSlot v b spans)

theorem local_only {v b spans table} (ok : check v b spans table = true)
    {s} (mem : s ∈ slots) (env : Serial.Environment) (reply : Serial.LocalReply) :
    selected table = rows ∧ matchesSlot v b spans s = true ∧ (2*s.id,6,0) ∈ table ∧
    Serial.targets env (Serial.decode (38,6)) (Serial.localState reply) ∧
    Serial.localState reply ≠ .internal ∧ Serial.localState reply ≠ .outside ∧
    Serial.localState reply ≠ .reentered := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1,ok.2 s mem,?_,(Serial.installed_local env reply).2⟩
  have h : (2*s.id,6,0) ∈ selected table := by
    rw [ok.1]
    exact List.mem_map_of_mem mem
  exact (List.mem_filter.mp h).1

#print axioms local_only
end Omega.Synchronization.Compiler.CliNumeric
