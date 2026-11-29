import Lean
import Init.Data.Bool

open Lean Elab Command

example (a b : Bool) : Bool.xor a b = (a != b) := rfl

-- Bound variables use their position in the complete declaration telescope.
def omegaBool (e : Expr) (arity : Nat) : Option String := do
  match e with
  | .bvar i =>
    if i < arity then return s!"b{arity - i - 1}" else none
  | .const ``Bool.false [] => some "false"
  | .const ``Bool.true [] => some "true"
  | .app (.const ``Bool.not []) a => return "(!" ++ (← omegaBool a arity) ++ ")"
  | .app (.app (.const op []) a) b =>
    let symbol ← match op with
      | ``Bool.and => some " && "
      | ``Bool.or => some " || "
      | ``Bool.xor => some " != "
      | _ => none
    return "(" ++ (← omegaBool a arity) ++ symbol ++ (← omegaBool b arity) ++ ")"
  | _ => none

example (x y : Bool) : decide (x = y) = (x == y) := by cases x <;> cases y <;> rfl
example (b : Bool) : decide (b = false) = !b := by cases b <;> rfl
example (b : Bool) : decide (b = true) = b := by cases b <;> rfl

example (p q : Prop) [Decidable p] [Decidable q] :
    (p ↔ q) ↔ (decide p = decide q) := by simp
example (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∧ q) = (decide p && decide q) := by by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
example (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
example (p q : Prop) [Decidable p] [Decidable q] :
    decide (p → q) = (!decide p || decide q) := by by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
example (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ↔ q) = (decide p == decide q) := by by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
example (p : Prop) [Decidable p] :
    decide (¬p) = !decide p := by by_cases hp : p <;> simp [hp]

-- For decidable propositions, the reverse implication may be proved by contraposition.
example (p q : Prop) [Decidable p] [Decidable q] :
    (p ↔ q) ↔ ((p → q) ∧ (¬p → ¬q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

-- Each supported proposition is decidable. Read the Boolean test for its truth.
partial def omegaProp (e : Expr) (arity : Nat) : Option String := do
  match e with
  | .app (.app (.app (.const ``Eq _) (.const ``Bool [])) a) b =>
    let lhs ← omegaBool a arity
    match b with
    | .const ``Bool.true [] => return lhs
    | .const ``Bool.false [] => return "(!" ++ lhs ++ ")"
    | _ => return "(" ++ lhs ++ " == " ++ (← omegaBool b arity) ++ ")"
  | .app (.app (.const op []) a) b =>
    let symbol ← match op with
      | ``And => some " && "
      | ``Or => some " || "
      | ``Iff => some " == "
      | _ => none
    return "(" ++ (← omegaProp a arity) ++ symbol ++ (← omegaProp b arity) ++ ")"
  | .app (.const ``Not []) a => return "(!" ++ (← omegaProp a arity) ++ ")"
  | .forallE _ p q _ =>
    -- A dependent conclusion would use the proof of its premise.
    if q.hasLooseBVar 0 then none else
      return "((!" ++ (← omegaProp p arity) ++ ") || " ++ (← omegaProp (q.instantiate1 (mkConst ``True)) arity) ++ ")"
  | _ => none

def boolStatement (e : Expr) (arity : Nat := 0) : Option (Nat × String × String) := do
  match e with
  | .forallE _ (.const ``Bool []) body _ => boolStatement body (arity + 1)
  | .app (.app (.app (.const ``Eq _) (.const ``Bool [])) a) b =>
    return (arity, ← omegaBool a arity, ← omegaBool b arity)
  | .app (.app (.const ``Iff []) a) b => return (arity, ← omegaProp a arity, ← omegaProp b arity)
  | _ => none

run_cmd do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst |>.filter (·.getPrefix == `Bool)
  for n in names.mergeSort Name.lt do
    let some (.thmInfo thm) := env.find? n | continue
    let some (arity, left, right) := boolStatement thm.type | continue
    let axioms ← Lean.collectAxioms n
    liftIO <| IO.println <| (Json.mkObj [("name", toJson n.toString), ("arity", toJson arity),
      ("left", toJson left), ("right", toJson right), ("axioms", toJson (axioms.map Name.toString))]).compress
