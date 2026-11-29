import Assembly

namespace Omega.Iota.NatRec

-- Closed syntax for one natural-number family and three supplied recursor arguments.
inductive Code where
  | const (decl : Nat) (levels : List Nat)
  | motive | zeroMinor | succMinor
  | app (fn arg : Code)
  | var (index : Nat)
  | lam (domain body : Code)
  | suspendedShift (t : Code) (cutoff amount : Nat)
  | suspendedLevels (t : Code) (args : List Nat)
  | suspendedUnder (t : Code) (depth : Nat) (args : List Code)

-- Recursive fields of this family have zero binders and no index templates.
-- The operations reached by Assembly.reduce on these fields are application
-- and shift at zero. Other fields would need an extended syntax and model.
private def ops : IotaHypothesis.Ops Code Nat where
  app := .app
  lam := .lam
  var := .var
  shift := fun t c a => if a = 0 then t else .suspendedShift t c a
  levels := fun t us => .ok (.suspendedLevels t us)
  under := .suspendedUnder

def numeral : Nat → Code
  | 0 => .const 1 []
  | n+1 => .app (.const 2 []) (numeral n)

def decode : Code → Option Nat
  | .const 1 [] => some 0
  | .app (.const 2 []) t => (decode t).map Nat.succ
  | _ => none

theorem decode_numeral (n) : decode (numeral n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral,decode,ih]

private def layout : Assembly.Layout := ⟨0, 0, 1, 2, 0⟩
private def rules : List (List (Assembly.Record Code)) :=
  [[], [⟨0, ⟨0, [], []⟩⟩]]

-- The family has no universe arguments. Its relevant motive supplies one.
def callAt (levels : List Nat) (major : Code) : Code :=
  .app (.app (.app (.app (.const 3 levels) .motive) .zeroMinor) .succMinor) major

def call (major : Code) : Code := callAt [0] major

private def selectCtor : Code → Option (Nat × List Code)
  | .const 1 [] => some (0, [])
  | .app (.const 2 []) t => some (1, [t])
  | _ => none

private def contract (major : Code) : Option Code := do
  let (k, fields) ← selectCtor major
  Assembly.reduce ops Code.const layout [.motive,.zeroMinor,.succMinor,major] fields [0] rules k

theorem zero_contract : contract (numeral 0) = some .zeroMinor := rfl
theorem succ_contract (n) : contract (numeral (n+1)) =
    some (.app (.app .succMinor (numeral n)) (call (numeral n))) := rfl

-- A value carries the motive at its own index. Successor can use its
-- predecessor result only if the predecessor field designates the same index.
abbrev MotiveAt (n : Nat) := Fin (n+1)

structure Answer where
  index : Nat
  value : MotiveAt index

def advance (expected : Nat) (a : Answer) : Option Answer :=
  if h : a.index = expected then
    some ⟨expected+1, (h ▸ a.value : MotiveAt expected).succ⟩
  else none

def eval : Nat → Code → Option Answer
  | 0, _ => none
  | _+1, .zeroMinor => some ⟨0, 0⟩
  | f+1, .app (.app .succMinor p) ih => do
    let expected ← decode p
    let a ← eval f ih
    advance expected a
  | f+1, .app (.app (.app (.app (.const 3 [0]) .motive) .zeroMinor) .succMinor) major => do
    let next ← contract major
    eval f next
  | _+1, _ => none

theorem succ_minor_typed (n fuel : Nat) (v : Fin (n+1)) (raw : Code)
    (evaluated : eval fuel raw = some ⟨n,v⟩) :
    eval (fuel+1) (.app (.app .succMinor (numeral n)) raw) = some ⟨n+1,v.succ⟩ := by
  change (do
    let expected ← decode (numeral n)
    let a ← eval fuel raw
    advance expected a) = _
  rw [decode_numeral, evaluated]
  change advance n ⟨n,v⟩ = _
  simp [advance]

-- The clock pays for one unfolding and then one minor interpretation per
-- constructor. The successor value is computed from the recursive result.
theorem computes_last (n extra : Nat) :
    eval (2*(n+1)+extra) (call (numeral n)) = some ⟨n, Fin.last n⟩ := by
  induction n with
  | zero =>
    rw [show 2*(0+1)+extra = extra+2 by omega]
    rfl
  | succ n ih =>
    have clock : 2*(n+1+1)+extra = (2*(n+1)+extra)+2 := by omega
    rw [clock]
    change (do
      let next ← contract (numeral (n+1))
      eval (2*(n+1)+extra+1) next) = _
    rw [succ_contract]
    exact succ_minor_typed n _ (Fin.last n) _ ih

theorem child_evidence (n extra : Nat) :
    ∃ raw, Assembly.child ops Code.const layout [.motive,.zeroMinor,.succMinor,numeral (n+1)]
        [numeral n] [0] ⟨0,⟨0,[],[]⟩⟩ = some raw ∧
      eval (2*(n+1)+extra) raw = some ⟨n,Fin.last n⟩ :=
  ⟨call (numeral n), rfl, computes_last n extra⟩

-- Supplying a genuine recursive call for the wrong predecessor is detectable
-- even when that call returns a well-typed answer in its own fiber.
theorem wrong_predecessor (n extra : Nat) :
    eval (2*(n+1)+extra+1) (.app (.app .succMinor (numeral (n+1))) (call (numeral n))) = none := by
  change (do
    let expected ← decode (numeral (n+1))
    let a ← eval (2*(n+1)+extra) (call (numeral n))
    advance expected a) = none
  rw [decode_numeral, computes_last]
  change advance (n+1) ⟨n, Fin.last n⟩ = none
  exact dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self n))

theorem omitted_motive_universe (n fuel : Nat) :
    eval fuel (callAt [] (numeral n)) = none := by
  cases fuel <;> rfl

#print axioms decode_numeral
#print axioms zero_contract
#print axioms succ_contract
#print axioms succ_minor_typed
#print axioms computes_last
#print axioms child_evidence
#print axioms wrong_predecessor
#print axioms omitted_motive_universe
end Omega.Iota.NatRec
