import Lean
import Init.Data.SInt.Lemmas
import Init.Data.UInt.Lemmas
import Init.Data.SInt.Bitwise
import Init.Data.UInt.Bitwise

open Lean Meta Elab Command

namespace OmegaProofs.FixedWidthEquations

-- A modular negation is subtraction from zero, including at the signed minimum.
example (x : Int8) : -x = 0 - x := (Int8.zero_sub x).symm
example (x : Int16) : -x = 0 - x := (Int16.zero_sub x).symm
example (x : Int32) : -x = 0 - x := (Int32.zero_sub x).symm
example (x : Int64) : -x = 0 - x := (Int64.zero_sub x).symm
example (x : UInt8) : -x = 0 - x := (UInt8.zero_sub x).symm
example (x : UInt16) : -x = 0 - x := (UInt16.zero_sub x).symm
example (x : UInt32) : -x = 0 - x := (UInt32.zero_sub x).symm
example (x : UInt64) : -x = 0 - x := (UInt64.zero_sub x).symm

-- Rebuild overloaded operations with the canonical instance for this carrier.
-- An equation written using another instance cannot silently change its meaning.
private partial def expression (e carrier : Expr) (variables : Array Expr) (scalar : String) :
    OptionT Term.TermElabM String := do
  if let some i := variables.idxOf? e then return s!"x{i}"
  let f := e.getAppFn
  let args := e.getAppArgs
  if f.isConstOf ``OfNat.ofNat && args.size == 3 then
    let some n := args[1]!.rawNatLit? | failure
    guard (← isDefEq e (← mkNumeral carrier n))
    return s!"{n}{scalar}"
  if f.isConstOf ``Neg.neg && args.size == 3 then
    let arg := args[2]!
    guard (← isDefEq e (← mkAppM ``Neg.neg #[arg]))
    return s!"(0{scalar} -% {← expression arg carrier variables scalar})"
  if f.isConstOf ``Complement.complement && args.size == 3 then
    let arg := args[2]!
    guard (← isDefEq e (← mkAppM ``Complement.complement #[arg]))
    return s!"(~{← expression arg carrier variables scalar})"
  guard (args.size == 6)
  let some op := f.constName? | failure
  let symbol ← match op with
    | ``HAdd.hAdd => pure "+%"
    | ``HSub.hSub => pure "-%"
    | ``HMul.hMul => pure "*%"
    | ``HAnd.hAnd => pure "&"
    | ``HOr.hOr => pure "|"
    | ``HXor.hXor => pure "^"
    | _ => failure
  let a := args[4]!
  let b := args[5]!
  guard (← isDefEq e (← mkAppM op #[a, b]))
  return s!"({← expression a carrier variables scalar} {symbol} {← expression b carrier variables scalar})"

-- This is the reverse direction used for negation preserving nonzero values.
example (p q : Prop) [Decidable p] [Decidable q] : (¬p → ¬q) ↔ (q → p) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private partial def comparison (e carrier : Expr) (xs : Array Expr) (scalar : String) :
    OptionT Term.TermElabM String := do
  if e.isAppOfArity ``And 2 then
    let a ← comparison e.getAppArgs[0]! carrier xs scalar
    let b ← comparison e.getAppArgs[1]! carrier xs scalar
    return s!"({a} && {b})"
  let op ← if e.isAppOfArity ``Eq 3 then pure "==" else if e.isAppOfArity ``Ne 3 then pure "!=" else failure
  guard (e.getAppArgs[0]! == carrier)
  return s!"({← expression e.getAppArgs[1]! carrier xs scalar} {op} {← expression e.getAppArgs[2]! carrier xs scalar})"

run_cmd do
  let env ← getEnv
  let carriers := [(``Int8, "i8"), (``Int16, "i16"), (``Int32, "i32"), (``Int64, "i64"),
                   (``UInt8, "u8"), (``UInt16, "u16"), (``UInt32, "u32"), (``UInt64, "u64")]
  let names := env.constants.toList.map Prod.fst |>.filter
    (fun n => carriers.any (fun (owner, _) => n.getPrefix == owner))
  for n in names.mergeSort Name.lt do
    let some (.thmInfo thm) := env.find? n | continue
    let some (owner, scalar) := carriers.find? (fun (owner, _) => n.getPrefix == owner) | continue
    let carrier := mkConst owner
    let row ← liftTermElabM <| forallTelescope thm.type fun xs body => OptionT.run do
      for x in xs do guard ((← inferType x) == carrier)
      let (left, right) ← if body.isAppOfArity ``Eq 3 && body.getAppArgs[0]! == carrier then do
          pure (← expression body.getAppArgs[1]! carrier xs scalar, ← expression body.getAppArgs[2]! carrier xs scalar)
        else if body.isAppOfArity ``Iff 2 then do
          pure (← comparison body.getAppArgs[0]! carrier xs scalar, ← comparison body.getAppArgs[1]! carrier xs scalar)
        else if body.isAppOfArity ``Ne 3 then do
          pure (← comparison body carrier xs scalar, "")
        else failure
      let axioms ← Lean.collectAxioms n
      return Json.mkObj [("name", toJson n.toString), ("scalar", toJson scalar),
        ("form", toJson (if body.isAppOfArity ``Iff 2 then "equivalence" else if body.isAppOfArity ``Ne 3 then "disequality" else "equation")),
        ("arity", toJson xs.size), ("left", toJson left), ("right", toJson right),
        ("axioms", toJson (axioms.map Name.toString))]
    if let some row := row then liftIO <| IO.println row.compress

end OmegaProofs.FixedWidthEquations
