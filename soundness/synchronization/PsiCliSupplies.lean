import PsiCliInvocation
import PsiCliClosure

namespace Omega.Synchronization.Compiler.CliSupplies
open Hosted Hosted.Link Serial CliCode

-- Keep checked providers separate from boundary imports. In particular
-- a declaration in an inactive machine is not an installed host adapter.
structure Installation where
  checked : List (Nat × Nat)
  descriptors : List Nat
  numeric : List Nat
  synchronous : List Nat
  -- Primitive boundary and the public completion it requires.
  completions : List (Nat × Nat)
  deriving DecidableEq

-- Only an ordinary call demands a host import. Process-exit sites are
-- bound by isolated-domain admission under the public requirement.
def demand (p : Program) (checked : CliClosure.Roster) : List Nat :=
  (CliClosure.reached p checked).filterMap fun k => if k%2 == 0 then some (k/2) else none

-- Project the bindings in canonical boundary order. The lock's exact
-- method intersection is checked separately by CliProduct.review.
def assemble (pub : ByteArray) (p : Program) (checked : CliClosure.Roster) : Option Installation := do
  let d ← CliDispatch.exits pub
  guard ((checked.map Prod.fst).Nodup ∧ checked.all (fun pair => pair.2 != 0))
  let imports := demand p checked
  let methods : List (Nat × Nat) := CliProduct.slots.map (fun (id,m) => (id,m.fact)) ++
    CliProduct.mapped.map (fun x => (x.1,4))
  let enabled := methods.filter fun m => imports.contains m.1
  let desc := (enabled.filter (·.2 == 4)).map Prod.fst
  let sync := (enabled.filter (·.2 == 11)).map Prod.fst
  guard (desc.length + sync.length = enabled.length)
  let numeric := (CliNumeric.slots.map (·.id)).filter imports.contains
  let origins : List Nat := (checked.map Prod.fst) ++ desc ++ sync ++ numeric ++ [d.primitive]
  guard origins.Nodup
  return ⟨checked,desc,numeric,sync,[(d.primitive,d.requirement)]⟩

def fresh (pub : ByteArray) (p : Program) : Option Installation := do
  assemble pub p (← CliClosure.resolve pub p)

-- Projection of visit_synchronization_bindings for this profile. The
-- completion bit belongs to the occurrence, not to the candidate. Sealed
-- placement requires absence of any competing supply. There is no timer.
def visit (i : Installation) (key : Nat) : Option (Nat × Nat) := do
  let id := key / 2
  let exit := key % 2 == 1
  let sealed := CliRuns.slots.any (·.id == id)
  let external := (i.completions.lookup id).isSome
  let adapters := [i.descriptors.contains id,i.numeric.contains id,i.synchronous.contains id]
  match i.checked.lookup id, adapters with
  | some m, [false,false,false] =>
    guard (!external && !sealed && m != 0)
    return (if exit then 3 else 2,m)
  | none, [false,false,false] =>
    if exit then
      guard (i.completions.lookup id == some 105 && !sealed)
      return (5,0)
    guard (!external)
    return (if sealed then 12 else 253,0)
  | none, [true,false,false] => guard (!exit && !external && !sealed); return (4,0)
  | none, [false,true,false] => guard (!exit && !external && !sealed); return (6,0)
  | none, [false,false,true] => guard (!exit && !external && !sealed); return (11,0)
  | _,_ => none

def capture (p : Program) (i : Installation) : Option Bindings :=
  (CliClosure.keys p).mapM fun k => do return (k,← visit i k)

-- Translation validation runs once, independently of any execution.
-- The result includes an installation witness, so failure on all inputs
-- cannot discharge the correspondence obligation.
variable {src pub lock pin} (t : CliPreflight.Ticket src pub lock pin)

structure Checked where
  supplies : Installation
  found : fresh pub t.program = some supplies
  captured : capture t.program supplies = some t.plan.table

def validate : Except String (Checked t) :=
  match h : fresh pub t.program with
  | none => .error "Rust CLI provider installation refused"
  | some i =>
    if k : capture t.program i = some t.plan.table then .ok ⟨i,h,k⟩
    else .error "Rust CLI projection differs from verified dispatch"

-- Observe the same identity comparison as execute_installed_mode. No
-- preflight plan, expected view or report is an input to this decision.
def agrees (recomputed : Option Installation) (supplied : Installation) : Bool :=
  decide (recomputed = some supplied)

def readmit (pub : ByteArray) (p : Program) (supplied : Installation) : Bool :=
  agrees (fresh pub p) supplied

theorem exact (validation : Checked t) {p : Program} {i : Installation}
    (loaded : CliCode.decode pub = .ok p) (same : readmit pub p i = true) :
    i = validation.supplies ∧ capture p i = some t.plan.table := by
  have hp := Except.ok.inj (t.decoded.symm.trans loaded)
  subst p
  have hi := Option.some.inj (validation.found.symm.trans (of_decide_eq_true same))
  exact ⟨hi.symm,hi ▸ validation.captured⟩

#print axioms exact
end Omega.Synchronization.Compiler.CliSupplies
