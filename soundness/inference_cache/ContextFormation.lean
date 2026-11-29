import ContextReturns
import ReturnRules
import VariableReturnRule

namespace Omega.Strengthening.Runtime.ContextFormation
open ArenaGrants StoredGraph CacheScope.Session ReturnSequence VariableWrites ReturnRules
open Omega.DriverFlow.Handles
open ContextReturns (Cache Mode)

private def inContext (cache : Cache) (bs : List Key) : Table Key :=
  fun q => ContextReturns.lookup cache q.1 q.2 bs

private def pi (cache : Cache) (r : Row) : Bool :=
  match r.read r.term, r.children with
  | some (.pi d b), [x,y] =>
    match childSort r.read (inContext cache r.bindings) d x,
          childSort r.read (inContext cache (r.bindings ++ [d])) b y with
    | some i, some j => literal r.read r.result == some (max i j)
    | _, _ => false
  | _, _ => false

private theorem pi_typed (prior : ContextReturns.WellTyped r.read sig cache)
    (stack : Stack r.read r.bindings.reverse ctx) (ok : pi cache r = true) :
    PhysicalTyping r.read sig ctx r.term r.result := by
  unfold pi at ok
  split at ok
  · rename_i d b x y row _
    split at ok
    · rename_i i j dom cod
      obtain ⟨A,readA,typedA⟩ := sort_child (ctx:=ctx)
        (fun _ _ _ found => ContextReturns.cache_typed prior found stack) dom
      have extended : Stack r.read (r.bindings ++ [d]).reverse ⟨ctx.depth+1,.ext ctx.ctx A⟩ := by
        simpa using Stack.extend stack readA
      obtain ⟨B,readB,typedB⟩ := sort_child (ctx:=⟨ctx.depth+1,.ext ctx.ctx A⟩)
        (fun _ _ _ found => ContextReturns.cache_typed prior found extended) cod
      exact ⟨.pi A B,.univ (max i j),.pi row readA readB,.univ (literal_row (beq_iff_eq.mp ok)),
        .pi typedA .refl typedB .refl⟩
    · contradiction
  · contradiction

-- A universe or a name can have the same typing in unrelated contexts.
-- When a rule depends on a binder, retain the actual binder vector.
def fresh (decls : List DeclarationEntry) (cache : Cache) (r : Row) : Option Mode :=
  if verify r.read decls (ContextReturns.uniformTable cache) r.term r.result r.children then some .uniform
  else if r.children.isEmpty && VariableReturnRule.verify r.rows r.bindings r.term r.result then some .bound
  else if pi cache r then some .bound
  else none

theorem sound (signed : ∀ r ∈ records, Declarations r.read decls sig) :
    ContextReturns.FreshSound sig records (fresh decls) := by
  intro cache r ctx mode seen _ _ prior stack ok
  unfold fresh at ok
  split at ok
  · rename_i valid
    cases ok
    exact ReturnRules.verified (signed r seen) (ContextReturns.uniform_typed prior) valid
  · split at ok
    · rename_i valid
      cases ok
      simp only [Bool.and_eq_true] at valid
      exact VariableReturnRule.verified valid.2 stack
    · split at ok
      · rename_i valid
        cases ok
        exact pi_typed prior stack valid
      · contradiction

#print axioms sound
end Omega.Strengthening.Runtime.ContextFormation
