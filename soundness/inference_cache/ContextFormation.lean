import ContextReturns
import ReturnRules
import VariableReturnRule
import ClosedFormation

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

-- A codomain can use the Pi's own binder even when the whole Pi is closed.
-- Type both children where they were queried, then decide where to reuse the result.
def fresh (decls : List DeclarationEntry) (cache : Cache) (r : Row) : Option Mode :=
  match r.read r.term with
  | some (.pi _ _) =>
    if pi cache r then some (if ClosedFormation.check r.rows r.term r.result then .uniform else .bound)
    else none
  | some (.variable _) =>
    if r.children.isEmpty && VariableReturnRule.verify r.rows r.bindings r.term r.result then some .bound
    else none
  | _ =>
    if verify r.read decls (ContextReturns.uniformTable cache) r.term r.result r.children then some .uniform
    else none

theorem sound (signed : ∀ r ∈ records, Declarations r.read decls sig) :
    ContextReturns.FreshSound sig records (fresh decls) := by
  intro cache r ctx mode seen _ _ prior stack ok
  unfold fresh at ok
  split at ok
  · split at ok
    · rename_i formed
      have typed := pi_typed prior stack formed
      by_cases closed : ClosedFormation.check r.rows r.term r.result = true
      · simp only [closed,ite_true,Option.some.injEq] at ok
        exact ok ▸ ClosedFormation.uniform closed typed
      · simp only [closed,Option.some.injEq] at ok
        exact ok ▸ typed
    · contradiction
  · split at ok
    · rename_i valid
      cases ok
      simp only [Bool.and_eq_true] at valid
      exact VariableReturnRule.verified valid.2 stack
    · contradiction
  · split at ok
    · rename_i valid
      cases ok
      exact ReturnRules.verified (signed r seen) (ContextReturns.uniform_typed prior) valid
    · contradiction

namespace Example
private def key (slot : Nat) : Key := ⟨slot,1⟩
private def u := key 1
private def higher := key 2
private def outer := key 3
private def zero := key 4
private def one := key 5
private def closedPi := key 6
private def openPi := key 7
private def rows : Rows :=
  [(u,.sort 0),(higher,.sort 1),(outer,.sort 0),(zero,.variable 0),(one,.variable 1),
   (closedPi,.pi u zero),(openPi,.pi u one)]
private def store (bs : List Key) (scope : Nat) (h k : Key) (children : List Child := []) : Row :=
  ⟨⟨.store,bs,scope,h,k⟩,rows,children⟩
private def hit (bs : List Key) (h : Key) : Row := ⟨⟨.hit,bs,0,h,higher⟩,rows,[]⟩
private def domain := store [] 0 u higher
private def inner := store [outer,u] 1 zero u
private def enclosing := store [outer,u] 1 one outer
private def closedWriter := store [outer] 0 closedPi higher [(0,u,higher),(1,zero,u)]
private def openWriter := store [outer] 0 openPi higher [(0,u,higher),(1,one,outer)]
private def closedReturns := [domain,inner,closedWriter,hit [] closedPi]
private def openReturns := [domain,enclosing,openWriter,hit [outer] openPi]

-- Both parents have scope zero. The first codomain refers to its own binder.
-- The second refers past it and can only reuse the writer's physical bindings.
theorem parent_reuse :
    ContextReturns.check (fresh []) rows closedReturns = true ∧
    ContextReturns.check (fresh []) rows openReturns = true ∧
    ContextReturns.check (fresh []) rows [domain,enclosing,openWriter,hit [u] openPi] = false ∧
    ContextReturns.check (fresh []) rows [domain,inner,{closedWriter with result := u}] = false ∧
    ContextReturns.check (fresh []) rows [domain,{inner with bindings := [u,u]},closedWriter] = false := by decide

theorem typed_sibling (sig : Sig) :
    ContextReturns.TypedReturn sig rows (hit [] closedPi) := by
  apply ContextReturns.check_sound (records:=closedReturns) (fresh:=fresh [])
  · apply sound
    intro r seen i e absent
    simp at absent
  · exact parent_reuse.1
  · simp [closedReturns]
end Example

#print axioms Example.parent_reuse
#print axioms Example.typed_sibling
#print axioms sound
end Omega.Strengthening.Runtime.ContextFormation
