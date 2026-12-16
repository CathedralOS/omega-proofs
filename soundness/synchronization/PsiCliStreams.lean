import PsiCliCode

namespace Omega.Synchronization.Compiler.CliStreams
open ExitWire SiteWire Hosted.Link

-- Linux write has the same syscall number at both slots. Check the
-- actual signed descriptor literal and the unsigned byte count at the
-- caller, and the scalar argument order in the forwarding machine.
structure Route where
  caller : Nat
  callerPos : Nat
  bridge : Nat
  bridgePos : Nat
  boundary : Nat

def stdout : Route := ⟨1465,49714208,2098,51747123,334⟩
def stderr : Route := ⟨1661,50012656,2254,52010792,347⟩

private def scalar (id sign bits : Nat) : Read Unit := do
  need ((← word64) == id) "stream scalar"
  tag 2; tag sign
  need ((← word16) == bits && (← word64) == 0) "qualified or mistyped stream scalar"

private def literal (op id sign bits : Nat) : Read Nat := do
  need ((← word64) == op) "stream constant ID"
  tag 0; tag 0; tag 1
  scalar id sign bits
  tag 1; tag sign
  let value ← word64
  need ((← word64) == 0) "stream constant high bits"
  tag 0
  return value

private def call (op kind target x y : Nat) : Read Unit := do
  need ((← operationHeader) == op) "stream call ID"
  let c ← get
  tag kind
  need ((← word64) == target && (← count) == 2) "stream target"
  need ((← word64) == x && (← word64) == y) "stream arguments"
  set c
  discard CliCode.operation
  tag 0

private def caller (r : Route) : Read Nat := do
  need ((← machineHeader r.caller) == (1,1) && (← blockHeader) == (1,4)) "stream caller"
  need ((← operationHeader) == 1) "stream cell"
  need (decide ((← CliCode.operation) = .localOp)) "nonlocal stream cell"
  tag 0
  let fd ← literal 2 2 1 32
  need ((← literal 3 3 2 64) == 1) "stream write count"
  call 4 39 r.bridge 2 3
  return fd

private def forward (r : Route) : Read Unit := do
  need ((← machineHeader r.bridge) == (1,1) && (← blockHeader) == (1,1)) "stream bridge"
  call 1 35 r.boundary 1 2
  discard (terminatorFor true)
  tag 0
  discard contractHeader
  need ((← count) == 2) "stream formals"
  scalar 1 1 32; scalar 2 2 64

def decode (pub : ByteArray) (r : Route) : Option (Nat × List Control.Description) := do
  let atPos := fun pos => ExitWire.Cursor.mk pub pos 95165337 CliProduct.Layout.hosted.nameCount
  let fd ← ((caller r).run' (atPos r.callerPos)).toOption
  let _ ← ((forward r).run' (atPos r.bridgePos)).toOption
  let (a,_) ← ((CliCode.machine r.caller).run' (atPos r.callerPos)).toOption
  let (b,_) ← ((CliCode.machine r.bridge).run' (atPos r.bridgePos)).toOption
  return (fd,[a,b])

-- Include dormant machines too. No other caller or guest provider may
-- enter the bridge, or call the final slot with a different operand.
def incoming (ms : List Control.Description) (r : Route) (t : Bindings) :=
  ms.flatMap fun m => m.blocks.flatMap fun b => b.sites.filterMap fun site =>
    let enters : Bool := match site with
      | .call id => id == r.bridge
      | .slot id exit => id == r.boundary ||
        (t.lookup (Control.slotKey id exit)).any (fun (_,dst) => dst == r.bridge)
      | _ => false
    if enters then some (m.id,site) else none

def Exact (ms : List Control.Description) (r : Route) (t : Bindings)
    (bodies : List Control.Description) : Prop :=
  t.lookup (Control.slotKey r.boundary false) = some (4,0) ∧
  ms.filter (fun m => m.id == r.caller || m.id == r.bridge) = bodies ∧
  incoming ms r t = [(r.caller,.call r.bridge),(r.bridge,.slot r.boundary false)]

instance (ms r t bodies) : Decidable (Exact ms r t bodies) := by unfold Exact; infer_instance

def check (pub : ByteArray) (ms : List Control.Description) (r : Route) (t : Bindings)
    (fd : Nat) : Bool :=
  match decode pub r with
  | some (value,bodies) => decide (value = fd ∧ Exact ms r t bodies)
  | none => false

theorem operand {pub ms r t fd} (ok : check pub ms r t fd = true) :
    ∃ bodies, decode pub r = some (fd,bodies) ∧ Exact ms r t bodies := by
  unfold check at ok
  split at ok
  · rename_i value bodies found
    obtain ⟨rfl,valid⟩ := of_decide_eq_true ok
    exact ⟨bodies,found,valid⟩
  · contradiction

#print axioms operand
end Omega.Synchronization.Compiler.CliStreams
