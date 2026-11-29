import RecursiveDecision

namespace Omega.FormationTyping.RecursiveDecision.Examples
open Omega.Dependent

private abbrev shape (k : Kind) : Tm n := .univ k (.lit 0)
private abbrev output : Tm n := shape .relevant

-- P, p : P, q : P, f : P → Type, h : Type → Type. Both sides have
-- the form h (f t); comparison must descend twice before the two inputs differ.
private abbrev arguments (k : Kind) : Ctx 3 :=
  .ext (.ext (.ext .empty (shape k)) (.var 0)) (.var 1)
private abbrev context (k : Kind) : Ctx 5 :=
  .ext (.ext (arguments k) (.pi (.var 2) output)) (.pi output output)
private abbrev subject (v : Fin 5) : Tm 5 :=
  .app (.var 0) (.app (.var 1) (.var v))
private abbrev probe (k : Kind) (d b : Nat) :=
  run 0 12 12 d (context k) (subject 3) (subject 2) output b

theorem nested_execution :
    probe .strict 3 0 = some (true,0) ∧
    probe .relevant 3 0 = some (false,0) ∧
    probe .strict 2 8 = none ∧
    probe .relevant 2 8 = none := by decide

private theorem actualContext (k : Kind) : Declarative.Formed 0 (context k) := by
  have bind : Declarative.Formed 0 (.ext .empty (shape k)) := .ext .empty (.sort trivial)
  have first : Declarative.Formed 0 (.ext (.ext .empty (shape k)) (.var 0)) :=
    .ext bind (.var 0)
  have args : Declarative.Formed 0 (arguments k) := .ext first (.var 1)
  have f : Declarative.Formed 0 (.ext (arguments k) (.pi (.var 2) output)) :=
    .ext args (.pi (.var 2) (.sort trivial))
  exact .ext f (.pi (.sort trivial) (.sort trivial))

private def observed (k : Kind) (depth : Nat) :=
  observe (actualContext k) 12 12 depth (subject 3) (subject 2) output 7

-- The later receiver can only continue when the original stage returned none.
-- A completed rejection still carries its original reduction budget.
theorem observation_closed :
    (observed .relevant 3 = some (.inl 7)) ∧
    (observed .relevant 2 = none) ∧
    (∃ tree, observed .strict 3 = some (.inr (7,tree))) := by
  refine ⟨rfl,rfl,?_⟩
  exact ⟨_,rfl⟩

private abbrev raw (s : Tm 5) : Tm 5 := .app (.lam output (.var 0)) s

theorem reduction_and_limits :
    run 0 12 12 1 (context .relevant) (raw (subject 3)) (raw (raw (subject 3))) output 3 = some (true,0) ∧
    run 0 12 12 1 (context .relevant) (raw (subject 3)) (raw (raw (subject 3))) output 2 = none ∧
    run 0 12 12 0 (context .relevant) (subject 3) (subject 3) output 8 = none ∧
    run 0 12 12 1 (context .relevant) (subject 3) (subject 3) output 0 = some (true,0) := by decide

-- With no inhabitant check before the internal Convert operation, both source
-- branches can be reached by test judgements outside the public result table.
theorem partial_outputs :
    run 0 12 12 1 (context .relevant) (.app (.var 3) (.var 3)) (.app (.var 3) (.var 2))
      output 0 = some (false,0) ∧
    run 0 12 12 1 (context .relevant) (.pi output output) (.lam output output)
      output 2 = none ∧
    run 0 12 12 1 (context .relevant) (.var 1) (.var 1) (.var 3) 4 = none := by decide

#print axioms nested_execution
#print axioms reduction_and_limits
#print axioms partial_outputs
#print axioms observation_closed
end Omega.FormationTyping.RecursiveDecision.Examples
