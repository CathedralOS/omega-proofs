import RuntimeArena
import RootCheck

namespace Omega.Strengthening.Runtime.ReflexiveConversion
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

-- Convert can deliver a Boolean directly or continue by inferring its carrier.
-- The state passed through the direct arm includes all the caller's resources.
def immediate (q : Query Key) (s : S) : Option (Bool × S) :=
  if q.left = q.right then some (true,s) else none

theorem immediate_iff {q : Query Key} {s last : S} :
    immediate q s = some (answer,last) ↔ q.left = q.right ∧ answer = true ∧ last = s := by
  by_cases same : q.left = q.right <;> simp [immediate,same,eq_comm]

def rule : Rule := ⟨.op "Convert" .converted, [], .delivered .converted⟩

-- This is the delivered-value point, before popping the caller's next frame.
-- Its frame stack and inference table are unchanged and it emits no writes.
theorem dispatch {q : Query Key} {state last : S}
    (hit : immediate q state = some (answer,last)) (member : rule ∈ program)
    (wiring : Wiring) (stack : List (Slot C Key)) (table : Table Key) :
    last = state ∧ Handles.Step wiring program
      ⟨.run "Convert" .converted,stack,table⟩ ⟨.converted answer,stack,table⟩ [] := by
  obtain ⟨_,rfl,rfl⟩ := immediate_iff.mp hit
  exact ⟨rfl,Handles.Step.fresh rule member rfl (by decide) rfl⟩

variable {read : Reader}

private theorem decoded {q : Query Key} {I T : Tm n} {s last : S}
    (hit : immediate q s = some (true,last))
    (left : Reads read q.left (erase I)) (right : Reads read q.right (erase T)) : I = T := by
  have same := (immediate_iff.mp hit).1
  rw [← same] at right
  have trees := unique_read left right
  exact Option.some.inj (((scope_exact _ _ I).mpr rfl).symm.trans ((scope_exact _ _ T).mpr trees))

-- Both source operands read at the caller's depth and the carrier reads at
-- the caller's actual handle. The caller supplies formation and typing.
theorem typed {q : Query Key} {s last : S} {I T A : Tm n}
    (hit : immediate q s = some (true,last))
    (left : Reads read q.left (erase I)) (right : Reads read q.right (erase T))
    (carrier : Reads read q.carrier (erase A))
    (formed : Checks sig Γ A (.univ l)) (operand : Checks sig Γ I A) :
    ∃ P : Tm n, Reads read q.carrier (erase P) ∧ Checks sig Γ P (.univ l) ∧
      Checks sig Γ I P ∧ Checks sig Γ T P ∧ Conv sig I T := by
  obtain rfl := decoded hit left right
  exact ⟨A,carrier,formed,operand,operand,_,.refl,.refl⟩

-- At CheckActual the inferred witness type occupies the left handle.
-- This specializes the comparison directly to the receiver's Checks judgment.
theorem checks {q : Query Key} {s last : S} {w I T : Tm n}
    (hit : immediate q s = some (true,last))
    (left : Reads read q.left (erase I)) (right : Reads read q.right (erase T))
    (inferred : Synth sig Γ w I) : Checks sig Γ w T := by
  obtain rfl := decoded hit left right
  exact ⟨I,inferred,I,.refl,.refl⟩

namespace Example
private def a : Key := ⟨4,2⟩
private def u : Key := ⟨5,2⟩
private def rows : Reader := fun h =>
  if h = a then some (.constant 0) else if h = u then some (.sort 0) else none

-- An unknown declaration has a well-scoped physical syntax tree and an
-- identical opposite operand, but no typing derivation in the empty signature.
theorem missing_declaration :
    let q : Query Key := ⟨a,a,u⟩
    immediate q () = some (true,()) ∧ Reads rows q.left (erase (.const 0 : Tm 0)) ∧
    Reads rows q.carrier (erase (.univ 0 : Tm 0)) ∧
    Checks (fun _ => none) .empty (.univ 0) (.univ 1) ∧
    ¬ ∃ A, Checks (fun _ => none) .empty (.const 0) A := by
  refine ⟨rfl,.const rfl,.univ rfl,⟨_,.sort,_,.refl,.refl⟩,?_⟩
  rintro ⟨_,_,d,_⟩
  cases d with
  | const found => cases found

theorem different_generation : immediate ⟨a,⟨a.slot,a.generation+1⟩,u⟩ () = none := rfl
end Example

#print axioms immediate_iff
#print axioms dispatch
#print axioms typed
#print axioms checks
#print axioms Example.missing_declaration
#print axioms Example.different_generation
end Omega.Strengthening.Runtime.ReflexiveConversion
