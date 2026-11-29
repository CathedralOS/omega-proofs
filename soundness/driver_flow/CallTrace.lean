import RootCheck

namespace Omega.DriverFlow.RootCheck.CallTrace
open Omega.DriverFlow.Handles
open Omega.DriverFlow.Compiled (program)

-- A lookup records the binding vector before Rust changes the active scope.
-- A return reads the request saved in the RememberInference frame.
inductive Event (B C H : Type)
  | hit (bindings : List B) (q : Request C H) (value : H)
  | miss (bindings : List B) (q : Request C H)
  | store (q : Request C H) (value : H)

def event (xs : List B) (st : State C H) : List (Event B C H) :=
  match st.point with
  | .infer q => match st.table q.key with
    | some k => [.hit xs q k]
    | none => [.miss xs q]
  | .inferred h => match st.stack with
    | .memo q :: _ => [.store q h]
    | _ => []
  | _ => []

def stores : List (Event B C H) → List (Write C H)
  | [] => []
  | .store q h :: rest => ⟨q,h⟩ :: stores rest
  | _ :: rest => stores rest

theorem stores_append (a b : List (Event B C H)) : stores (a ++ b) = stores a ++ stores b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [stores,ih]

private theorem emitted [DecidableEq H] {a b : State C H} (xs : List B)
    (step : Handles.Step Compiled.operands program a b wrote) : stores (event xs a) = wrote := by
  cases step with
  | hit _ _ _ _ found => simp [event,found,stores]
  | miss _ _ _ _ found _ => simp [event,found,stores]
  | fresh | record => rfl
  | parent _ _ _ _ ready _ =>
    rename_i oldPoint _ _ _
    cases oldPoint <;> first | rfl | contradiction

-- The same tick supplies the operands and the binder movement. Capturing
-- the two independently would permit a lookup to acquire a sibling's binders.
abbrev Execution [DecidableEq H] (p : Host B C H) :=
  LoggedExec p ([] : List (Event B C H)) (fun xs st rest => event xs st ++ rest)

theorem captured [DecidableEq H] {p : Host B C H} {s : Control B C H} (ran : LoggedExec p () (fun _ _ _ => ()) s final hist token) :
    ∃ events, Execution p s final hist events := by
  induction ran with
  | done => exact ⟨[],.done⟩
  | issue _ ih => obtain ⟨_,r⟩ := ih; exact ⟨_,.issue r⟩
  | tick step scope _ ih => obtain ⟨_,r⟩ := ih; exact ⟨_,.tick step scope r⟩
  | deliver x seen _ ih => obtain ⟨_,r⟩ := ih; exact ⟨_,.deliver x seen r⟩

theorem original [DecidableEq H] {p : Host B C H} {s : Control B C H} (ran : Execution p s final hist events) :
    Exec p s final hist ∧ (stores events).reverse = hist := by
  induction ran with
  | done => exact ⟨.done,rfl⟩
  | issue _ ih => exact ⟨.issue ih.1,ih.2⟩
  | tick step scope _ ih =>
    refine ⟨.tick step scope ih.1,?_⟩
    rw [stores_append,List.reverse_append,ih.2,emitted _ step]
    cases step <;> simp
  | deliver x seen _ ih => exact ⟨.deliver x seen ih.1,ih.2⟩

structure Opening (B C H : Type) where
  bindings : List B
  request : Request C H
  initial : Table H

structure Returned (B C H : Type) extends Opening B C H where
  child : H
  beforeStore : Table H

def Returned.write (r : Returned B C H) : Write C H := ⟨r.request,r.child⟩

-- The most recent unmatched miss owns the next remember frame. Its input
-- table can differ from the table left by its children.
inductive Paired {B C H : Type} [DecidableEq H] :
    List (Opening B C H) → Table H → List (Event B C H) → Table H → List (Returned B C H) → Prop where
  | done : Paired [] m [] m []
  | hit : m q.key = some h → Paired stack m events final rs →
      Paired stack m (.hit xs q h :: events) final rs
  | miss : m q.key = none → Paired (⟨xs,q,m⟩::stack) m events final rs →
      Paired stack m (.miss xs q :: events) final rs
  | store : Paired stack (put m q.key h) events final rs →
      Paired (⟨xs,q,initial⟩::stack) m (.store q h :: events) final (⟨⟨xs,q,initial⟩,h,m⟩::rs)

def collect [DecidableEq H] (stack : List (Opening B C H)) (m : Table H) :
    List (Event B C H) → Option (List (Returned B C H))
  | [] => if stack.isEmpty then some [] else none
  | .hit _ _ _ :: tail => collect stack m tail
  | .miss xs q :: tail => collect (⟨xs,q,m⟩::stack) m tail
  | .store q h :: tail => do
    let opening :: rest := stack | none
    let later ← collect rest (put m q.key h) tail
    return ⟨opening,h,m⟩ :: later

theorem Paired.collected [DecidableEq H] {stack : List (Opening B C H)}
    (pairs : Paired stack m events final rs) :
    collect stack m events = some rs ∧ rs.map Returned.write = stores events := by
  induction pairs with
  | done => exact ⟨rfl,rfl⟩
  | hit _ _ ih => exact ih
  | miss _ _ ih => exact ih
  | store _ ih => exact ⟨by simp [collect,ih.1],by simp [stores,Returned.write,ih.2]⟩

private def requests : List (Slot C H) → List (Request C H)
  | [] => []
  | .pending _ :: rest => requests rest
  | .memo q :: rest => q :: requests rest

private theorem pushed (fs : List Frame) (rest : List (Slot C H)) :
    requests (push fs rest) = requests rest := by
  unfold push
  induction fs.reverse with
  | nil => rfl
  | cons _ tail ih => exact ih

private def table : Control B C H → Table H
  | .ready _ _ m => m
  | .busy _ _ _ st => st.table

private def pending : Control B C H → List (Request C H)
  | .ready .. => []
  | .busy _ _ _ st => requests st.stack

private theorem tick_pairs [DecidableEq H] {a b : State C H} (xs : List B)
    (step : Handles.Step Compiled.operands program a b wrote)
    (stack : List (Opening B C H)) (aligned : stack.map Opening.request = requests a.stack)
    (later : ∀ next : List (Opening B C H), next.map Opening.request = requests b.stack →
      ∃ rs, Paired next b.table events final rs) :
    ∃ rs, Paired stack a.table (event xs a ++ events) final rs := by
  cases step with
  | hit _ _ _ _ found =>
    obtain ⟨rs,tail⟩ := later stack aligned
    exact ⟨rs,by simpa [event,found] using Paired.hit (xs:=xs) found tail⟩
  | miss _ _ _ _ found _ =>
    rename_i q caller newPoint _
    obtain ⟨rs,tail⟩ := later (⟨xs,q,_⟩::stack) (by simp [pushed,requests,aligned])
    exact ⟨rs,by simpa [event,found] using Paired.miss found tail⟩
  | fresh =>
    exact later stack (by simpa [pushed] using aligned)
  | parent _ _ _ _ ready _ =>
    obtain ⟨rs,tail⟩ := later stack (by simpa [pushed,requests] using aligned)
    rename_i oldPoint _ _ _
    cases oldPoint <;> first | exact ⟨rs,tail⟩ | contradiction
  | record =>
    cases stack with
    | nil => contradiction
    | cons o rest =>
      cases o with | mk bindings q initial =>
        obtain ⟨eq,eqs⟩ := List.cons.inj aligned
        cases eq
        obtain ⟨rs,tail⟩ := later rest eqs
        exact ⟨_,Paired.store tail⟩

theorem paired [DecidableEq H] {p : Host B C H} {s : Control B C H}
    (ran : Execution p s final hist events) (stack : List (Opening B C H))
    (aligned : stack.map Opening.request = pending s) :
    ∃ rs, Paired stack (table s) events final rs := by
  induction ran generalizing stack with
  | done =>
    cases stack with
    | nil => exact ⟨[],.done⟩
    | cons => contradiction
  | issue _ ih => exact ih stack aligned
  | tick step scope _ ih => exact tick_pairs _ step stack aligned ih
  | deliver x seen _ ih => exact ih stack aligned

theorem ready_pairs [DecidableEq H] {p : Host B C H}
    (ran : Execution p (.ready script ctx initial) final hist events) :
    ∃ rs, Paired [] initial events final rs ∧ collect [] initial events = some rs ∧
      (rs.map Returned.write).reverse = hist := by
  obtain ⟨rs,pairs⟩ := paired ran [] rfl
  exact ⟨rs,pairs,pairs.collected.1,by rw [pairs.collected.2,(original ran).2]⟩

#print axioms ready_pairs

#print axioms captured
#print axioms original
end Omega.DriverFlow.RootCheck.CallTrace
