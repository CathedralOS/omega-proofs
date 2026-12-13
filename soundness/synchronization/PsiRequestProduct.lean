import PsiSelfProjection

namespace Omega.Synchronization.Compiler.RequestProduct

open SelfProjection

-- The decoded module supplies all rows of its single entry block.
-- A byte instruction carries its wire immediate and suspension flag.
structure Operation where
  tag : UInt8
  immediate : UInt64
  suspension : UInt8
  deriving DecidableEq

structure Product where
  operations : List Operation
  ending : UInt8
  report : Compatibility.Summary

def rows (m : Product) : List Input :=
  (m.operations.map fun op => .instruction op.tag (selector op.tag op.immediate)) ++
    [.ending m.ending]

-- The producer's result selects the shape. A single integer constant
-- must return the very same byte. No other operation fits either case.
def admits (result : Option UInt8) (m : Product) : Bool :=
  match result with
  | none => decide (m.operations = [] ∧ m.ending = 13 ∧ m.report = ⟨1,0,0,0⟩)
  | some value =>
    decide (m.operations = [⟨1,value.toUInt64,0⟩] ∧ m.ending = 2 ∧ m.report = ⟨2,0,0,0⟩)

theorem no_suspension {m : Product} {result : Option UInt8} (ok : admits result m = true)
    {op : Operation} (mem : op ∈ m.operations) : op.suspension = 0 := by
  cases result <;> simp [admits] at ok <;> simp [ok.1] at mem
  subst op
  rfl

theorem neutral {p : Projection} (table : review p = true)
    {m : Product} {result : Option UInt8} (ok : admits result m = true) :
    Compatibility.check m.report ((rows m).map (project p)) = true := by
  rw [funext (agrees table)]
  cases result <;> simp [admits] at ok <;> unfold rows <;>
    rw [ok.1, ok.2.1, ok.2.2] <;> rfl

theorem deadlock_free {p : Projection} (table : review p = true)
    {m : Product} {result : Option UInt8} (ok : admits result m = true)
    (env : Serial.Environment) {s}
    (path : Serial.Reachable env (Serial.neutralRows ((rows m).map expected)) s) :
    s ≠ .internal ∧ s ≠ .reentered :=
  neutral_safe table (neutral table ok) env path

#print axioms no_suspension
#print axioms neutral
#print axioms deadlock_free
end Omega.Synchronization.Compiler.RequestProduct
