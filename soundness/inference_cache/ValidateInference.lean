import Lean
import InferenceCallTree

open Lean Meta Elab Tactic

namespace Omega.Strengthening.Runtime.RecursiveInference.FiniteReceiptValidation

/-- One proof of the complete input and output of a recursive lookup. -/
private structure Equation where
  lhs : Expr
  rhs : Expr
  proof : Expr

-- Compute ordinary operations until evaluation encounters a recursive child.
-- A child answer is usable only at its complete input, including its table.
private partial def replaceChild (expr : Expr) (child : FVarId) (answer : Equation) : MetaM (Option (Expr × Expr)) := do
  if !expr.containsFVar child then return none
  let e ← withTransparency .all (whnf expr)
  if e.getAppFn == mkFVar child then
    if ← withTransparency .all (isDefEq e answer.lhs) then return some (answer.rhs,answer.proof)
    return none
  if e.isApp then
    let args := e.getAppArgs
    for i in [:args.size] do
      let arg := args[i]!
      if !arg.containsFVar child || arg.isLambda || arg.isForall then continue
      if let some (newArg,eq) ← replaceChild arg child answer then
        let argType ← inferType arg
        let fn ← withLocalDeclD `value argType fun v => do
          mkLambdaFVars #[v] (mkAppN e.getAppFn (args.set! i v))
        try
          let proof ← mkAppM ``congrArg #[fn,eq]
          check proof
          return some (mkAppN e.getAppFn (args.set! i newArg),proof)
        catch _ => continue
  if let .proj n idx arg := e then
    if let some (v,eq) ← replaceChild arg child answer then
      let fn ← withLocalDeclD `value (← inferType arg) fun x => mkLambdaFVars #[x] (.proj n idx x)
      let proof ← mkAppM ``congrArg #[fn,eq]
      return some (.proj n idx v,proof)
  return none

elab "replay_receipts " child:ident " with " entries:term,* : tactic => withMainContext do
  let fn := (← elabTerm (← `($child)) none).fvarId!
  let mut answers := #[]
  for stx in entries.getElems do
    let proof ← elabTerm stx none
    let ty ← withTransparency .all (whnf (← inferType proof))
    let some (_,lhs,rhs) := ty.eq? | throwError "expected a child receipt"
    answers := answers.push ⟨lhs,rhs,proof⟩
  let goal ← getMainGoal
  let target ← withTransparency .all (whnf (← goal.getType))
  let some (_,lhs,rhs) := target.eq? | throwError "expected a parent inference return"
  let mut current := lhs
  let mut proof ← mkEqRefl lhs
  for answer in answers do
    let some (next,eq) ← replaceChild current fn answer |
      throwError "recorded child does not match the recursive call on its complete input"
    proof ← mkAppM ``Eq.trans #[proof,eq]
    current := next
  unless ← withTransparency .all (isDefEq current rhs) do
    throwError "the receipts do not yield the recorded return and complete final state"
  goal.assign proof
  replaceMainGoal []

-- Produce the ordinary Valid.node proof throughout a concrete, finite tree.
-- Kernel reduction checks table expressions as functions, including their
-- default cases. Extensionally equal tables with different definitions can
-- require an explicit equality proof before running this tactic.
syntax "validate_inference" : tactic

private def childrenProof : Nat → TacticM (TSyntax `term)
  | 0 => `(term| fun i => Fin.elim0 i)
  | n+1 => do
    let tail ← childrenProof n
    `(term| fun i => Fin.cases (by validate_inference) $tail i)

elab_rules : tactic
  | `(tactic| validate_inference) => withMainContext do
    let target ← withTransparency .all (whnf (← getMainTarget))
    unless target.isAppOf ``InferenceCallTree.Valid do throwError "expected inference tree validity"
    let tree ← withTransparency .all (whnf target.appArg!)
    unless tree.isAppOf ``InferenceCallTree.Tree.node do throwError "expected an observable finite node"
    let c ← withTransparency .all (reduce tree.appFn!.appArg!)
    let some count ← withTransparency .all (evalNat c).run |
      throwError "expected a concrete number of children"
    let family ← childrenProof count
    let callback := mkIdent `recordedChild
    let responds := mkIdent `recordedAnswer
    let answers ← (List.range count).toArray.mapM fun i => do
      let index := Syntax.mkNumLit (toString i)
      `(term| $responds $index)
    evalTactic (← `(tactic| refine InferenceCallTree.Valid.node $family ?_))
    evalTactic (← `(tactic| intro $callback:ident $responds:ident))
    evalTactic (← `(tactic| replay_receipts $callback:ident with $answers,*))

end Omega.Strengthening.Runtime.RecursiveInference.FiniteReceiptValidation
