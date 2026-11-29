import Ordinary

namespace Omega.FormationTyping.ConversionDecision
open Omega.Dependent Omega.FormationLevels Omega.IndexTyping Omega.FormationTyping.Declarative
open Omega.FormationTyping.Ordinary (Comparison)

/-- Successful comparison records the two actual weak-head calls, followed by
    the ordered subcomparisons. The budget returned by each premise is the
    entire budget supplied to the next one. -/
inductive Trace : {n : Nat} → Tm n → Tm n → Nat → Nat → Prop where
  | var : Head.run fuel a [] = some (.var i,r) →
      Head.run r b [] = some (.var i,left) → Trace a b fuel left
  | univ : Head.run fuel a [] = some (.univ k l,r) →
      Head.run r b [] = some (.univ k l',left) →
      OmegaProofs.Universe.levelsEqual (toUniverse l) (toUniverse l') = true → Trace a b fuel left
  | pi : Head.run fuel a [] = some (.pi A B,r) → Head.run r b [] = some (.pi C D,s) →
      Trace A C s next → Trace B D next left → Trace a b fuel left
  | lam : Head.run fuel a [] = some (.lam A B,r) → Head.run r b [] = some (.lam C D,s) →
      Trace A C s next → Trace B D next left → Trace a b fuel left
  | app : Head.run fuel a [] = some (.app f x,r) → Head.run r b [] = some (.app g y,s) →
      Trace f g s next → Trace x y next left → Trace a b fuel left

private theorem through_heads (lh : Head.run fuel a [] = some (l,r))
    (rh : Head.run r b [] = some (h,s)) (heads : Equal l h) : Equal a b :=
  (Equal.beta (ParamAgreement.run_compatible lh)).trans
    (heads.trans (Equal.beta (ParamAgreement.run_compatible rh)).symm)

theorem Trace.equal (p : Trace a b fuel left) : Equal a b := by
  induction p with
  | var lh rh => exact through_heads lh rh (.beta .refl)
  | univ lh rh eq => exact through_heads lh rh (.level (OmegaProofs.Universe.levelsEqual_sound _ _ eq))
  | pi lh rh _ _ A B => exact through_heads lh rh (.pi A B)
  | lam lh rh _ _ A B => exact through_heads lh rh (.lam A B)
  | app lh rh _ _ f x => exact through_heads lh rh (.app f x)

theorem Trace.remaining_le (p : Trace a b fuel left) : left ≤ fuel := by
  induction p with
  | var lh rh | univ lh rh _ =>
    exact Nat.le_trans (Head.budget_and_steps _ _ _ rh).1 (Head.budget_and_steps _ _ _ lh).1
  | pi lh rh _ _ A B | lam lh rh _ _ A B | app lh rh _ _ A B =>
    exact Nat.le_trans B (Nat.le_trans A (Nat.le_trans (Head.budget_and_steps _ _ _ rh).1
      (Head.budget_and_steps _ _ _ lh).1))

private instance : DecidableEq Kind := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

private abbrev Checked := {n : Nat} → (a b : Tm n) → (fuel : Nat) → Option {left // Trace a b fuel left}

private def children (rec : Checked) {a b : Tm n} (l h : Tm n)
    (lh : Head.run fuel a [] = some (l,r)) (rh : Head.run r b [] = some (h,s)) :
    Option {left // Trace a b fuel left} :=
  match l,h with
  | .var i,.var j =>
    if eq : i = j then some ⟨s,.var lh (by simpa only [eq] using rh)⟩ else none
  | .univ k l,.univ k' l' =>
    if kind : k = k' then
      if eq : OmegaProofs.Universe.levelsEqual (toUniverse l) (toUniverse l') = true then
        some ⟨s,.univ lh (by simpa only [kind] using rh) eq⟩
      else none
    else none
  | .pi A B,.pi C D => do
    let ⟨next,p⟩ ← rec A C s
    let ⟨left,q⟩ ← rec B D next
    return ⟨left,.pi lh rh p q⟩
  | .lam A B,.lam C D => do
    let ⟨next,p⟩ ← rec A C s
    let ⟨left,q⟩ ← rec B D next
    return ⟨left,.lam lh rh p q⟩
  | .app f x,.app g y => do
    let ⟨next,p⟩ ← rec f g s
    let ⟨left,q⟩ ← rec x y next
    return ⟨left,.app lh rh p q⟩
  | _,_ => none

/-- The depth limits recursive observations below constructors. Only head
    beta contractions spend reduction fuel. Proof fields erase when run. -/
private def checked : Nat → Checked
  | 0 => fun _ _ _ => none
  | limit+1 => fun a b fuel =>
    match lh : Head.run fuel a [] with
    | none => none
    | some (l,r) =>
      match rh : Head.run r b [] with
      | none => none
      | some (h,_s) => children (@checked limit) l h lh rh

/-- This fragment compares weak heads using compatible beta and semantic
    universe equality. The resulting equality is context independent, so the
    comparison needs neither the ambient context nor its expected type.
    Production conversion also has type-directed cases, including eta. -/
def decision (limit : Nat) : Comparison :=
  ⟨fun _ a b _ fuel => ((checked limit) a b fuel).map Subtype.val⟩

def termEquality (steps : Nat) (a b : Tm n) (fuel : Nat) : Option { _left : Nat // Equal a b } :=
  (checked steps a b fuel).map fun p => ⟨p.val,p.property.equal⟩

theorem decision_trace (ok : (decision limit).run Γ a b sort fuel = some left) :
    Trace a b fuel left := by
  change ((checked limit) a b fuel).map Subtype.val = some left at ok
  cases result : checked limit a b fuel with
  | none => simp [result] at ok
  | some observed =>
    obtain ⟨r,witness⟩ := observed
    have eq : r = left := Option.some.inj (by simpa only [result,Option.map_some] using ok)
    exact eq ▸ witness

theorem decision_sound (limit u : Nat) : (decision limit).Sound u := by
  intro n Γ a b k l fuel left _ _ _ ok
  exact (decision_trace ok).equal

theorem ordinary_engine_sound (limit u depth : Nat) :
    Ordinary.EngineSound u (@Ordinary.engine u (decision limit) depth) :=
  Ordinary.engine_sound (decision_sound limit u) depth

namespace Example
private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev X : Tm n := .univ .relevant (.param 0)
private abbrev X' : Tm n := .univ .relevant (.join (.param 0) (.lit 0))
private abbrev universeOfX : Tm n := .univ .relevant (.next (.param 0))
private def red (t : Tm n) := Tm.app (.lam universeOfX (.var 0)) t
private abbrev leftPi : Tm 0 := .pi (red X) (red (red X))
private abbrev rightPi : Tm 0 := .pi (red X') (red X')

/-- Five reductions are distributed across the two domains and two bodies.
    The normalized levels are syntactically distinct. -/
theorem shared_fuel :
    (decision 2).run .empty leftPi rightPi universeOfX 7 = some 2 ∧
    (decision 2).run .empty leftPi rightPi universeOfX 5 = some 0 ∧
    (decision 2).run .empty leftPi rightPi universeOfX 4 = none ∧
    (decision 1).run .empty leftPi rightPi universeOfX 7 = none := by decide

private abbrev withX : Ctx 1 := .ext .empty U
private abbrev withF : Ctx 2 := .ext withX (.pi (.var 0) (.var 1))
private abbrev withFG : Ctx 3 := .ext withF (.pi (.var 1) (.var 2))
private abbrev fnType : Tm 3 := .pi (.var 2) (.var 3)
private abbrev wrapG : Tm 3 := .lam (.var 2) (.app (.var 1) (.var 0))
private abbrev wrapF : Tm 3 := .lam (.var 2) (.app (.var 2) (.var 0))

theorem congruence_and_limits :
    (decision 3).run withFG wrapG wrapG fnType 0 = some 0 ∧
    (decision 3).run withFG wrapG wrapF fnType 0 = none ∧
    (decision 3).run withFG wrapG (.var 0) fnType 8 = none ∧
    (decision 1).run .empty X (.univ .strict (.param 0)) universeOfX 8 = none ∧
    (decision 1).run .empty X (.univ .relevant (.next (.param 0))) universeOfX 8 = none := by decide

end Example

#print axioms Trace.equal
#print axioms Trace.remaining_le
#print axioms decision_trace
#print axioms decision_sound
#print axioms ordinary_engine_sound
#print axioms Example.shared_fuel
#print axioms Example.congruence_and_limits
end Omega.FormationTyping.ConversionDecision
