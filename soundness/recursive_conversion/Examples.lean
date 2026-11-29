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
    run 0 12 12 1 (context .relevant) (.pi output output) (.var 1)
      output 2 = none ∧
    run 0 12 12 1 (context .relevant) (.var 1) (.var 1) (.var 3) 4 = none := by decide

private abbrev hVar : Tm 5 := .var 0
private abbrev written (v : Tm 6) : Tm 5 := .lam output v
private abbrev smallBody : Tm 6 := FunctionEta.freshApp hVar
private abbrev copyOut (v : Tm 6) : Tm 6 := .app (.lam output (.var 0)) v
private abbrev extendedHead : Tm 5 := written smallBody
private abbrev goal : Tm 5 := .pi output output

-- A true result alone cannot distinguish which of the source's overlapping
-- lambda patterns supplied the proof.
private def effect : Trace u Γ a b T → List String
  | .strict _ => ["strict"]
  | .variable _ => ["variable"]
  | .identical _ => ["structural"]
  | .heads _ _ tree => "heads" :: effect tree
  | .application _ _ args children => "application" :: (effect args ++ effect children)
  | .bothLambda _ _ child => "bodies" :: effect child
  | .etaLeft _ _ child => "left" :: effect child
  | .etaRight _ _ child => "right" :: effect child

private def detail (p q T : Tm 5) (depth budget : Nat) : Option (Nat × List String) := do
  let (left,d) ← acceptedTrace (actualContext .relevant) 12 12 depth p q T budget
  return (left,effect d)

theorem output_from_eta :
    detail extendedHead hVar goal 2 0 = some (0,["heads","left","structural"]) ∧
    detail hVar extendedHead goal 2 0 = some (0,["heads","right","structural"]) ∧
    detail extendedHead (written (copyOut smallBody)) goal 2 1 =
      some (0,["heads","bodies","heads","structural"]) ∧
    detail extendedHead (written (copyOut smallBody)) goal 2 0 = none := by decide

private abbrev viaExpected (p : Tm 5) : Tm 5 := .app (.lam (Tm.univ .relevant (.lit 1)) (wk p)) (shape .relevant)

theorem fresh_scope_and_budget :
    run 0 12 12 2 (context .relevant) extendedHead hVar (viaExpected goal) 1 = some (true,0) ∧
    run 0 12 12 2 (context .relevant) extendedHead hVar (viaExpected goal) 0 = none ∧
    run 0 12 12 3 (context .relevant) (written (.var 0)) hVar goal 0 = none ∧
    run 0 12 12 3 (context .relevant) (.pi output output) (written (.var 0)) output 7 = some (false,7) := by decide

#print axioms output_from_eta
#print axioms fresh_scope_and_budget
#print axioms nested_execution
#print axioms reduction_and_limits
#print axioms partial_outputs
#print axioms observation_closed
end Omega.FormationTyping.RecursiveDecision.Examples
