import VariableWrites

namespace Omega.Strengthening.Runtime.VariableReturnRule
open ArenaGrants StoredGraph CacheScope.Session

abbrev Rows := List (Key × TermRow Key)

-- binding_position first adds one to a u32, then subtracts from the depth.
def storedBinding (bindings : List Key) (index : Nat) : Option Key :=
  if index < 2^32-1 ∧ index < bindings.length then
    bindings[bindings.length-1-index]?
  else none

private theorem newest {bindings : List Key} (found : storedBinding bindings index = some h) :
    bindings.reverse[index]? = some h := by
  unfold storedBinding at found
  split at found
  · rename_i bound
    rwa [VariableWrites.row_from_end bound.2]
  · contradiction

def shifted (rows after : Rows) (storedDepth index : Nat) (stored out : Key) : Bool :=
  let ids := rows.map Prod.fst
  let read := fun h => rows.lookup h
  match reindex read ids, rank ids stored with
  | some v, some i =>
    match readTerm (v.graph []) ids.length storedDepth i with
    | some a => VariableWrites.checked read (fun h => after.lookup h) index stored out (erase a)
    | none => false
  | _, _ => false

def verify (rows : Rows) (bindings : List Key) (h k : Key) : Bool :=
  match rows.lookup h with
  | some (.variable index) =>
    match storedBinding bindings index with
    | some stored => shifted rows rows (bindings.length-(index+1)) index stored k
    | none => false
  | _ => false

private theorem lifted_return {rows : Rows} (ok : shifted rows rows depth index stored k = true) :
    Nonempty (VariableWrites.Return (fun h => rows.lookup h) index stored k) := by
  unfold shifted at ok
  dsimp only at ok
  split at ok
  · split at ok
    · exact ⟨⟨_,_,_,fun _ _ r => r,fun _ _ r => r,ok⟩⟩
    · contradiction
  · contradiction

theorem verified {rows : Rows} {bindings : List Key} {ctx : Locals} {sig : Sig}
    (ok : verify rows bindings h k = true)
    (stack : VariableWrites.Stack (fun j => rows.lookup j) bindings.reverse ctx) :
    PhysicalTyping (fun j => rows.lookup j) sig ctx h k := by
  unfold verify at ok
  split at ok
  · rename_i index subject
    split at ok
    · rename_i stored binding
      obtain ⟨ret⟩ := lifted_return ok
      obtain ⟨i,m,A,r,rfl,slot,result⟩ := VariableWrites.lifted_binding stack (newest binding) ret
      exact ⟨.var i,ctx.ctx.get i,.var subject,(binding_slot_type slot).1.symm ▸ result,.var i⟩
    · contradiction
  · contradiction

#print axioms verified

namespace Examples
private def key (slot : Nat) : Key := ⟨slot,1⟩

-- The same variable occurs free in the domain and bound in the codomain.
-- Selecting the middle binder moves only the first occurrence by two.
private def rows : Rows :=
  [(key 1,.sort 0), (key 2,.variable 0), (key 3,.variable 1), (key 4,.variable 2),
   (key 5,.pi (key 2) (key 2)), (key 6,.pi (key 3) (key 2)),
   (key 7,.pi (key 4) (key 2)), (key 8,.pi (key 4) (key 4))]
private def bindings := [key 1,key 5,key 1]
private def ctx : Locals := ⟨3,.ext (.ext (.ext .empty (.univ 0)) (.pi (.var 0) (.var 0))) (.univ 0)⟩

theorem shifted_middle (sig : Sig) :
    PhysicalTyping (fun j => rows.lookup j) sig ctx (key 3) (key 7) := by
  apply verified (bindings:=bindings) (by decide)
  exact .extend (.extend (.extend .empty (.univ rfl)) (.pi rfl (.var rfl) (.var rfl))) (.univ rfl)

theorem changed_return_refused :
    verify rows bindings (key 3) (key 5) = false ∧
    verify rows bindings (key 3) (key 6) = false ∧
    verify rows bindings (key 3) (key 8) = false ∧
    verify rows [key 5,key 1,key 1] (key 3) (key 7) = false ∧
    verify rows bindings (key 3) ⟨7,2⟩ = false := by decide

#print axioms shifted_middle
#print axioms changed_return_refused
end Examples
end Omega.Strengthening.Runtime.VariableReturnRule
