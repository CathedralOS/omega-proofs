import PsiCliProduct
import PsiSiteBody

namespace Omega.Synchronization.Compiler.CliFlock
open ExitWire Hosted.Link

-- The CLI's Linux flock is reached through a guest provider and two
-- scalar forwarding calls. Locations are offsets in the authenticated
-- semantic section, never supplied by the inspector or the dispatch.
structure Route where
  caller : Nat
  first : Nat
  second : Nat
  callerPos : Nat
  providerPos : Nat
  firstPos : Nat
  secondPos : Nat

def route : CliProduct.Layout → Route
  | .original => ⟨985,1154,1716,45057452,41967782,47912290,49651336⟩
  | .hosted => ⟨1001,1170,1736,45688387,42510891,48543225,50288213⟩

private def args (kind dst fd arg : Nat) : Read Unit := do
  tag kind
  need ((← word64) == dst) "wrong destination"
  need ((← count) == 2) "wrong scalar arity"
  need ((← word64) == fd) "wrong descriptor operand"
  need ((← word64) == arg) "wrong operation operand"
  emptyLists (if kind == 35 then 3 else 4)
  tag 0 -- no suspension crossing

private def pass (id kind dst : Nat) : Read Unit := do
  need ((← SiteWire.machineHeader id) == (1,1)) "expected single entry"
  need ((← SiteWire.blockHeader) == (1,1)) "expected a single forwarding operation"
  need ((← SiteWire.operationHeader) == 1) "wrong operation"
  args kind dst 1 2

private def skipOp : Read Unit := do
  discard SiteWire.operationHeader
  discard SiteWire.operationKind
  tag 0

-- Operation five defines a signed i32. The next operation supplies its
-- result as the second scalar argument of boundary 143. The structural
-- argument list in the inspector does not encode these scalar operands.
private def flagValue (id : Nat) : Read Nat := do
  need ((← SiteWire.machineHeader id) == (1,4)) "wrong locking machine"
  need ((← SiteWire.blockHeader) == (1,2)) "wrong preparation block"
  skipOp; skipOp
  discard SiteWire.terminator
  tag 0
  let (block,n) ← SiteWire.blockHeader
  need (block == 2 && n ≥ 4) "wrong lock block"
  skipOp; skipOp
  need ((← word64) == 5) "wrong constant operation"
  tag 0; tag 0; tag 1
  need ((← word64) == 3) "wrong result ID"
  tag 2; tag 1
  need ((← word16) == 32) "expected signed i32"
  need ((← word64) == 0) "qualified flags"
  tag 1; tag 1 -- signed integer constant, little-endian i128
  let flags ← word64
  need (flags < 2^31 && (← word64) == 0) "invalid flags"
  tag 0
  need ((← SiteWire.operationHeader) == 6) "wrong call operation"
  args 35 143 2 3
  return flags

def decode (v : CliProduct.Layout) (pub : ByteArray) :
    Option (Nat × List Control.Description) := do
  let r := route v
  let cursor := fun pos => ExitWire.Cursor.mk pub pos (35 + v.semanticBytes) v.nameCount
  let some flags := ((flagValue r.caller).run' (cursor r.callerPos)).toOption | none
  let _ ← ((pass 302 33 r.first).run' (cursor r.providerPos)).toOption
  let _ ← ((pass r.first 33 r.second).run' (cursor r.firstPos)).toOption
  let _ ← ((pass r.second 35 327).run' (cursor r.secondPos)).toOption
  -- Require independent, complete machine decodes at the same starts.
  let bodies ← [(302,r.providerPos),(r.caller,r.callerPos),(r.first,r.firstPos),
    (r.second,r.secondPos)].mapM fun (id,pos) =>
      (((SiteWire.machineFor true id).run' (cursor pos)).toOption.map Prod.fst)
  return (flags,bodies)

-- Include every incoming control edge in an active machine, also calls
-- through a different provider slot and completions bound to a guest.
def incoming (r : Route) (code : List Control.Description) (live : Nat → Bool)
    (t : Bindings) : List (Nat × Control.Site) :=
  let protectedIds := [302,r.first,r.second]
  code.flatMap fun m =>
    if live m.id then m.blocks.flatMap fun b => b.sites.filterMap fun site =>
      let enters : Bool := match site with
        | .call id => protectedIds.contains id
        | .slot id isExit =>
          id == 327 || id == 143 ||
            (t.lookup (Control.slotKey id isExit)).any (fun (_,dest) => protectedIds.contains dest)
        | _ => false
      if enters then some (m.id,site) else none
    else []

def expected (r : Route) : List (Nat × Control.Site) :=
  [(302,.call r.first),(r.caller,.slot 143 false),(r.first,.call r.second),
    (r.second,.slot 327 false)]

def check (v : CliProduct.Layout) (pub : ByteArray) (code : List Control.Description)
    (live : Nat → Bool) (t : Bindings) (catalog : List Nat) : Bool :=
  let r := route v
  let ids := [302,r.caller,r.first,r.second]
  match decode v pub with
  | none => false
  | some (flags,bodies) =>
    CliServices.permitted flags && ids.all live && catalog.isEmpty &&
    decide (code.filter (fun m => ids.contains m.id) = bodies ∧
      t.lookup (Control.slotKey 143 false) = some (2,302) ∧
      t.lookup (Control.slotKey 327 false) = some (4,0) ∧
      incoming r code live t = expected r)

-- The proof uses the reviewed Linux syscall, an immutable publication
-- and the same code, live predicate and table as the mandatory graph.
-- Ordinary SSA argument passing and host realization remain assumptions.
theorem nonwaiting {v pub code live t catalog} (ok : check v pub code live t catalog = true) :
    let r := route v
    let ids := [302,r.caller,r.first,r.second]
    (327,CliServices.flock) ∈ CliProduct.slots ∧ catalog = [] ∧
    ∃ flags bodies, decode v pub = some (flags,bodies) ∧
      ids.all live = true ∧ code.filter (fun m => ids.contains m.id) = bodies ∧
      t.lookup (Control.slotKey 143 false) = some (2,302) ∧
      t.lookup (Control.slotKey 327 false) = some (4,0) ∧
      incoming (route v) code live t = expected (route v) ∧
      ∀ holders desc, CliServices.lockResult holders desc flags ≠ .waiting := by
  unfold check at ok
  dsimp only at ok ⊢
  split at ok
  · contradiction
  · rename_i flags bodies found
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨by decide,List.isEmpty_iff.mp ok.1.2,flags,bodies,found,ok.1.1.2,ok.2.1,
      ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,CliServices.nonwaiting ok.1.1.1⟩

#print axioms nonwaiting
end Omega.Synchronization.Compiler.CliFlock
