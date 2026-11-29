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

def boolEquality (e : Expr) (arity : Nat := 0) : Option (Nat × String × String) := do
  match e with
  | .forallE _ (.const ``Bool []) body _ => boolEquality body (arity + 1)
  | .app (.app (.app (.const ``Eq _) (.const ``Bool [])) a) b =>
    return (arity, ← omegaBool a arity, ← omegaBool b arity)
  | _ => none

run_cmd do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst |>.filter (·.getPrefix == `Bool)
  for n in names.mergeSort Name.lt do
    let some (.thmInfo thm) := env.find? n | continue
    let some (arity, left, right) := boolEquality thm.type | continue
    let axioms ← Lean.collectAxioms n
    liftIO <| IO.println <| (Json.mkObj [("name", toJson n.toString), ("arity", toJson arity),
      ("left", toJson left), ("right", toJson right), ("axioms", toJson (axioms.map Name.toString))]).compress
