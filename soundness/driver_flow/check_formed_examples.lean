import CheckFormed

namespace Omega.DriverFlow.CheckFormed.Examples

-- Every callback must consume the next event at its exact operands and binding stack.
private abbrev Log := List (List Nat)

private def consume (log : Log) (event : List Nat) (out : α) : Option (α × Log) := do
  let first :: rest := log | none
  guard (first == event)
  return (out,rest)

private def ops (same : Bool) : Ops Log Nat Nat where
  infer log ctx h := consume log ([0,h] ++ ctx) (100+h)
  sort log ctx h i := consume log ([1,h,i] ++ ctx) (200+h)
  row _ h := match h with
    | 10 => some (.lam 11 12)
    | 21 => some (.pi 22 23)
    | 99 => none
    | _ => some .var
  head log ctx h := consume log ([2,h] ++ ctx) (h+1)
  insert log l := consume log [3,l] (1000+l)
  structural _ l r := same && l == 11 && r == 22
  compare log ctx l r c :=
    consume log ([4,l,r,c,1] ++ ctx) true <|> consume log ([4,l,r,c,0] ++ ctx) false

private def goal (ctx : List Nat) (e : Nat) : Log :=
  [[0,e] ++ ctx, [1,e,100+e] ++ ctx]

private def fallback (ctx : List Nat) (w e : Nat) : Log :=
  [[3,200+e], [0,w] ++ ctx, [4,100+w,e,1200+e,1] ++ ctx]

private def domain : Log := goal [8] 20 ++ [[2,20,8]] ++ goal [8] 22 ++ [[3,222]]
private def annotation : Log := goal [8] 1222 ++ fallback [8] 11 1222
private def body : Log := goal [8,11] 23 ++ fallback [8,11] 12 23

-- The submitted and expected annotations have different handles, including on the fast path.
example : run (ops true) 2 [8] 10 20 (domain ++ [[4,11,22,1222,1,8]] ++ body) =
    some (.checked [8],[]) := by decide
example : run (ops false) 2 [8] 10 20 (domain ++ annotation ++ [[4,11,22,1222,1,8]] ++ body) =
    some (.checked [8],[]) := by decide
example : run (ops true) 2 [8] 10 20 (domain ++ [[4,11,22,1222,0,8]] ++ body) =
    some (.mismatch 22 11,body) := by decide

-- A lambda against a non-Pi head compares its inferred type with the original goal.
example : run (ops true) 1 [8] 10 30 (goal [8] 30 ++ [[2,30,8]] ++ fallback [8] 10 30) =
    some (.checked [8],[]) := by decide
example : run (ops true) 1 [8] 17 30 (goal [8] 30 ++ [[3,230],[0,17,8],[4,117,30,1230,0,8]]) =
    some (.mismatch 30 117,[]) := by decide
example : run (ops true) 1 [8] 99 30 (goal [8] 30 ++ fallback [8] 99 30) = none := by decide
example : run (ops true) 1 [8] 17 30 ([[0,30,8]] ++ fallback [8] 17 30) = none := by decide

end Omega.DriverFlow.CheckFormed.Examples
