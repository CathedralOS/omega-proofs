import CompiledHandles

namespace Omega.DriverFlow.ObservedHandleStep
open Handles

-- Rust lists the active frame first. Keep names in this order while the
-- compiled rule table retains Rust's order of pushes.
structure Snapshot (C H : Type) where
  point : Handles.Point C H
  frames : List String

structure Update (C H : Type) where
  stack : List (Slot C H)
  table : Table H
  writes : List (Write C H)

def frameNames (stack : List (Slot C H)) : List String :=
  stack.map fun f => f.erase.name

private def Legal [DecidableEq H] (w : Wiring) (r : Rule) (old new : Handles.Point C H)
    (stack : List (Slot C H)) (table : Table H) (u : Update C H) : Prop :=
  ∀ {program : List Rule}, r ∈ program →
    Handles.Step w program ⟨old,stack,table⟩ ⟨new,u.stack,u.table⟩ u.writes

private def resume [DecidableEq H] (w : Wiring) (r : Rule)
    (old new : Handles.Point C H) (stack : List (Slot C H)) (table : Table H) :
    Option {u : Update C H // Legal w r old new stack table u} := by
  cases stack with
  | nil => exact none
  | cons top tail =>
    cases top with
    | pending f =>
      if other : f ≠ remember then
        if src : r.source = .frame f then
          if ready : old.erase = .delivered old.erase.kind then
            if chosen : new.erase = r.next then
              exact some ⟨⟨push r.pushed tail,table,[]⟩,
                fun hr => .parent r hr src other ready chosen⟩
            else exact none
          else exact none
        else exact none
      else exact none
    | memo req =>
      cases old with
      | inferred child =>
        cases new with
        | inferred value =>
          if src : r.source = .frame remember then
            if r.pushed = [] ∧ r.next = .delivered .inferred then
              if valueEq : value = w.forward.read req.term child then
                subst value
                exact some ⟨⟨tail,put table req.key (w.store.read req.term child),[⟨req,child⟩]⟩,
                  fun hr => .record r hr src⟩
              else exact none
            else exact none
          else exact none
        | _ => exact none
      | _ => exact none

-- At a miss the saved request carries its complete context and handle. At a
-- store the only source of the key is this saved frame; the child comes from
-- the delivered point. Neither operation accepts a proposed post-step table.
private def candidate [DecidableEq H] (w : Wiring) (r : Rule)
    (old new : Handles.Point C H) (stack : List (Slot C H)) (table : Table H) :
    Option {u : Update C H // Legal w r old new stack table u} := by
  cases old with
  | infer req =>
    if src : r.source = .op "Infer" .inferred then
      if lookup : table req.key = none then
        cases frames : r.pushed with
        | nil => exact none
        | cons f fs =>
          if memo : f = remember then
            subst f
            if chosen : new.erase = r.next then
              exact some ⟨⟨push fs (.memo req :: stack),table,[]⟩,
                fun hr => .miss r hr src frames lookup chosen⟩
            else exact none
          else exact none
      else
        let child := (table req.key).get (Option.isSome_iff_ne_none.mpr lookup)
        have found : table req.key = some child := (Option.some_get _).symm
        cases new with
        | inferred value =>
          if frames : r.pushed = [] then
            if r.next = .delivered .inferred then
              if valueEq : value = w.hit.read req.term child then
                subst value
                exact some ⟨⟨stack,table,[]⟩,fun hr => .hit r hr src frames found⟩
              else exact none
            else exact none
          else exact none
        | _ => exact none
    else exact none
  | run name kind =>
    if other : name ≠ "Infer" then
      if src : r.source = .op name kind then
        if chosen : new.erase = r.next then
          exact some ⟨⟨push r.pushed stack,table,[]⟩,fun hr => .fresh r hr src other chosen⟩
        else exact none
      else exact none
    else exact none
  | checked | converted _ | inferred _ => exact resume w r _ new stack table

private def checked [DecidableEq H] (w : Wiring) (r : Rule) (before after : Snapshot C H)
    (stack : List (Slot C H)) (table : Table H) :
    Option {u : Update C H // Legal w r before.point after.point stack table u ∧
      frameNames stack = before.frames ∧ frameNames u.stack = after.frames} := do
  if incoming : frameNames stack = before.frames then
    let u ← candidate w r before.point after.point stack table
    if outgoing : frameNames u.val.stack = after.frames then
      return ⟨u.val,u.property,incoming,outgoing⟩
    else none
  else none

-- The joined driver can select this rule together with the scope rule from
-- the same MIR path. A successful update retains both physical stack checks.
def single [DecidableEq H] (w : Wiring) (r : Rule) (before after : Snapshot C H)
    (stack : List (Slot C H)) (table : Table H) : Option (Update C H) :=
  (checked w r before after stack table).map Subtype.val

variable {before after : Snapshot C H} {stack : List (Slot C H)} {table : Table H}

theorem single_sound [DecidableEq H] (member : r ∈ program)
    (ok : single w r before after stack table = some (u : Update C H)) :
    Handles.Step w program ⟨before.point,stack,table⟩ ⟨after.point,u.stack,u.table⟩ u.writes := by
  obtain ⟨⟨_,valid,_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact valid member

theorem single_frames [DecidableEq H]
    (ok : single w r before after stack table = some (u : Update C H)) :
    frameNames stack = before.frames ∧ frameNames u.stack = after.frames := by
  obtain ⟨⟨_,_,frames⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact frames

def advance [DecidableEq H] (w : Wiring) (program : List Rule) (before after : Snapshot C H)
    (stack : List (Slot C H)) (table : Table H) : Option (Update C H) :=
  program.findSome? fun r => single w r before after stack table

private theorem selected {f : A → Option B} {xs : List A} (ok : xs.findSome? f = some b) :
    ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    cases result : f x with
    | none =>
      obtain ⟨y,mem,returns⟩ := ih (by simpa [List.findSome?,result] using ok)
      exact ⟨y,List.mem_cons_of_mem _ mem,returns⟩
    | some y =>
      obtain rfl : y = b := by simpa [List.findSome?,result] using ok
      exact ⟨x,List.mem_cons_self,result⟩

theorem advance_sound [DecidableEq H]
    (ok : advance w program before after stack table = some (u : Update C H)) :
    Handles.Step w program ⟨before.point,stack,table⟩ ⟨after.point,u.stack,u.table⟩ u.writes := by
  obtain ⟨r,member,returns⟩ := selected ok
  exact single_sound member returns

#print axioms single_sound
#print axioms single_frames
#print axioms advance_sound

def leafRule : Rule := ⟨.op "Infer" .inferred,[remember],.delivered .inferred⟩
def storeRule : Rule := ⟨.frame remember,[],.delivered .inferred⟩

theorem single_leaf_miss [DecidableEq H] (q : Request C H) (k : H) (t : Table H)
    (missing : t q.key = none) :
    single Handles.Compiled.operands leafRule ⟨.infer q,[]⟩ ⟨.inferred k,[remember.name]⟩ [] t =
      some ⟨[.memo q],t,[]⟩ := by
  simp [single,checked,candidate,leafRule,frameNames,Point.erase,Slot.erase,push,missing]

theorem single_leaf_store [DecidableEq H] (q : Request C H) (k : H) (t : Table H) :
    single Handles.Compiled.operands storeRule ⟨.inferred k,[remember.name]⟩ ⟨.inferred k,[]⟩ [.memo q] t =
      some ⟨[],put t q.key k,[⟨q,k⟩]⟩ := by
  simp [single,checked,candidate,resume,storeRule,Handles.Compiled.operands,Operand.read,
    frameNames,Slot.erase]

namespace Examples

private def caller : Request Unit Nat := ⟨(),3,false,4⟩
private def child : Request Unit Nat := ⟨(),3,false,9⟩
private abbrev query (q : Request Unit Nat) (frames : List String) : Snapshot Unit Nat :=
  ⟨.infer q,frames⟩
private abbrev delivered (h : Nat) (frames : List String) : Snapshot Unit Nat :=
  ⟨.inferred h,frames⟩
private abbrev tick := advance (C:=Unit) (H:=Nat) Handles.Compiled.operands DriverFlow.Compiled.program

-- Two suspended requests have the same term and different open-scope keys.
-- The child's result must be written at the inner key before the caller resumes.
private def childStore (result : Nat) (afterFrames : List String) : Option (Update Unit Nat) := do
  let here := delivered 17 [remember.name,remember.name]
  let miss ← tick (query child [remember.name]) here [.memo caller] (fun _ => none)
  tick here (delivered result afterFrames) miss.stack miss.table

theorem compiled_child_store :
    ((childStore 17 [remember.name]).map fun u =>
      (u.table child.key,u.table caller.key,u.writes.map fun w => (w.request.key,w.child))) =
      some (some 17,none,[(child.key,17)]) := by decide

theorem wrong_return_or_pop :
    (childStore 19 [remember.name]).isNone = true ∧
    (childStore 17 []).isNone = true := by decide

-- A hit must forward the value already at this key. The same return point
-- from a vacant key would require a newly pushed remember frame.
theorem compiled_hit :
    (tick (query child []) (delivered 17 []) [] (put (fun _ => none) child.key 17)).isSome = true ∧
    (tick (query child []) (delivered 18 []) [] (put (fun _ => none) child.key 17)).isNone = true ∧
    (tick (query child []) (delivered 17 []) [] (fun _ => none)).isNone = true := by decide

end Examples

#print axioms Examples.compiled_child_store
#print axioms Examples.wrong_return_or_pop
#print axioms Examples.compiled_hit

end Omega.DriverFlow.ObservedHandleStep
