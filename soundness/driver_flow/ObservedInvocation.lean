import ObservedHandleStep

namespace Omega.DriverFlow.ObservedInvocation
open Handles ObservedHandleStep

abbrev Edge (C H : Type) := Rule × Snapshot C H

structure Returned (C H : Type) where
  value : H
  table : Table H
  writes : List (Write C H)
  remaining : List (Edge C H)

private theorem push_tail (fs : List Frame) (xs tail : List (Slot C H)) :
    push fs (xs ++ tail) = push fs xs ++ tail := by simp [push,List.append_assoc]

-- Extending a tick with the caller's actual stack preserves every pending
-- frame payload and saved request, including contexts without equality tests.
theorem append_caller [DecidableEq H] {a b : Handles.State C H}
    (transition : Handles.Step w program a b writes) (caller : List (Slot C H)) :
    Handles.Step w program ⟨a.point,a.stack ++ caller,a.table⟩
      ⟨b.point,b.stack ++ caller,b.table⟩ writes := by
  cases transition with
  | hit r mem src frames found => exact .hit r mem src frames found
  | miss r mem src frames found next =>
    dsimp only
    rw [←push_tail]
    exact .miss r mem src frames found next
  | fresh r mem src other next =>
    dsimp only
    rw [←push_tail]
    exact .fresh r mem src other next
  | parent r mem src other ready next =>
    dsimp only
    rw [←push_tail]
    exact .parent r mem src other ready next
  | record r mem src => exact .record r mem src

private def atReturn (point : Handles.Point C H) (inner : List (Slot C H)) : Option H :=
  match point, inner with
  | .inferred k, [] => some k
  | _,_ => none

private theorem atReturn_iff {point : Handles.Point C H} {inner : List (Slot C H)} :
    atReturn point inner = some k ↔ point = .inferred k ∧ inner = [] := by
  cases point <;> cases inner <;> simp [atReturn]

private theorem still_within {point : Handles.Point C H} {inner caller : List (Slot C H)}
    (busy : atReturn point inner = none) :
    ∀ h, point = .inferred h → inner ++ caller ≠ caller := by
  rintro h rfl eq
  cases inner with
  | nil => contradiction
  | cons x rest =>
    have := congrArg List.length eq
    simp at this
    omega

-- Each input frame list contains the caller suffix. Project only that suffix
-- away for 'single', so the checker can never consume a frame owned by the
-- caller. Restoring the identical suffix recovers the full physical tick.
private def trim (s : Snapshot C H) (caller : List (Slot C H)) : Option (Snapshot C H) :=
  let top := s.frames.take (s.frames.length - caller.length)
  if top ++ frameNames caller = s.frames then some ⟨s.point,top⟩ else none

private theorem trim_point (ok : trim (s : Snapshot C H) caller = some u) : u.point = s.point := by
  unfold trim at ok
  dsimp only at ok
  split at ok <;> cases ok
  rfl

private def tick [DecidableEq H] (w : Wiring) (program : List Rule) (caller : List (Slot C H))
    (here : Snapshot C H) (edge : Edge C H) (inner : List (Slot C H)) (table : Table H) :
    Option (Update C H) :=
  if edge.1 ∈ program then do
    let before ← trim here caller
    let after ← trim edge.2 caller
    single w edge.1 before after inner table
  else none

private theorem tick_sound [DecidableEq H] {here : Snapshot C H} {edge : Edge C H}
    (ok : tick w program caller here edge inner table = some u) :
    Handles.Step w program ⟨here.point,inner ++ caller,table⟩
      ⟨edge.2.point,u.stack ++ caller,u.table⟩ u.writes := by
  unfold tick at ok
  by_cases member : edge.1 ∈ program
  · simp only [member,↓reduceIte] at ok
    obtain ⟨a,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,second,done⟩ := Option.bind_eq_some_iff.mp rest
    have step := append_caller (single_sound member done) caller
    simpa only [trim_point first,trim_point second] using step
  · simp [member] at ok

private def scan [DecidableEq H] (w : Wiring) (program : List Rule) (caller : List (Slot C H)) :
    List (Edge C H) → Snapshot C H → List (Slot C H) → Table H →
      List (Write C H) → Option (Returned C H)
  | [],here,inner,table,hist =>
    (atReturn here.point inner).map fun k => ⟨k,table,hist,[]⟩
  | edge :: rest,here,inner,table,hist =>
    match atReturn here.point inner with
    | some k => some ⟨k,table,hist,edge :: rest⟩
    | none => do
      let u ← tick w program caller here edge inner table
      scan w program caller rest edge.2 u.stack u.table (u.writes ++ hist)

private theorem scan_sound [DecidableEq H] {here : Snapshot C H} {edges : List (Edge C H)}
    (path : Invocation w program caller q initial ⟨here.point,inner ++ caller,table⟩ hist)
    (ok : scan w program caller edges here inner table hist = some r) :
    Invocation w program caller q initial ⟨.inferred r.value,caller,r.table⟩ r.writes := by
  induction edges generalizing here inner table hist with
  | nil =>
    obtain ⟨k,stop,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨point,closed⟩ := atReturn_iff.mp stop
    simpa [point,closed] using path
  | cons edge rest ih =>
    cases stop : atReturn here.point inner with
    | some k =>
      simp only [scan,stop,Option.some.injEq] at ok
      subst r
      obtain ⟨point,closed⟩ := atReturn_iff.mp stop
      simpa [point,closed] using path
    | none =>
      simp only [scan,stop] at ok
      obtain ⟨u,step,later⟩ := Option.bind_eq_some_iff.mp ok
      exact ih (.next path (still_within stop) (tick_sound step)) later

def cut [DecidableEq H] (w : Wiring) (program : List Rule) (entry : Snapshot C H)
    (caller : List (Slot C H)) (initial : Table H) (edges : List (Edge C H)) :
    Option (Returned C H) :=
  match entry.point with
  | .infer _ =>
    if entry.frames = frameNames caller then scan w program caller edges entry [] initial []
    else none
  | _ => none

variable {entry : Snapshot C H} {caller : List (Slot C H)} {initial : Table H}

theorem cut_sound [DecidableEq H] (entryIs : entry.point = .infer q)
    (ok : cut w program entry caller initial edges = some (r : Returned C H)) :
    Invocation w program caller q initial ⟨.inferred r.value,caller,r.table⟩ r.writes := by
  unfold cut at ok
  simp only [entryIs] at ok
  split at ok
  · apply scan_sound (here:=entry) (inner:=[]) _ ok
    simp only [entryIs,List.nil_append]
    exact .start
  · contradiction

private theorem invocation_run [DecidableEq H] {last : Handles.State C H}
    (path : Invocation w program caller q initial last hist) :
    Handles.Run w program ⟨.infer q,caller,initial⟩ last hist := by
  induction path with
  | start => exact .start
  | next _ _ step ih => exact .next ih step

theorem cut_cache [DecidableEq H] (entryIs : entry.point = .infer q)
    (ok : cut Handles.Compiled.operands DriverFlow.Compiled.program entry caller initial edges =
      some (r : Returned C H)) :
    r.table q.key = some r.value ∧ ∀ key, r.table key = Handles.replay initial key r.writes := by
  have inv := cut_sound entryIs ok
  have wire : Handles.Compiled.operands = identityWiring := by decide
  rw [wire] at inv
  exact ⟨(first_return inv).1,cache_history (invocation_run inv)⟩

-- For a fresh leaf, the physical trace contains the lookup, its delivered
-- child under RememberInference, and the return to the original caller.
def leafCut [DecidableEq H] (points : List (Snapshot C H))
    (caller : List (Slot C H)) (initial : Table H) : Option (Returned C H) :=
  match points with
  | [a,b,c] => cut Handles.Compiled.operands DriverFlow.Compiled.program a caller initial
      [(leafRule,b),(storeRule,c)]
  | _ => none

private theorem trim_above (point : Handles.Point C H) (above : List String)
    (caller : List (Slot C H)) :
    trim ⟨point,above ++ frameNames caller⟩ caller = some ⟨point,above⟩ := by
  simp [trim,frameNames]

-- Leave later caller work untouched, even when it delivers the same handle.
theorem fresh_leaf_prefix [DecidableEq H] (caller : List (Slot C H)) (q : Request C H)
    (initial : Table H) (k : H) (later : List (Edge C H)) (missing : initial q.key = none) :
    cut Handles.Compiled.operands DriverFlow.Compiled.program ⟨.infer q,frameNames caller⟩ caller initial
      ((leafRule,⟨.inferred k,remember.name :: frameNames caller⟩) ::
       (storeRule,⟨.inferred k,frameNames caller⟩) :: later) =
      some ⟨k,put initial q.key k,[⟨q,k⟩],later⟩ := by
  have member1 : leafRule ∈ DriverFlow.Compiled.program := by decide
  have member2 : storeRule ∈ DriverFlow.Compiled.program := by decide
  have lookup := single_leaf_miss q k initial missing
  have store := single_leaf_store q k initial
  have start := trim_above (.infer q) [] caller
  have pushed := trim_above (.inferred k) [remember.name] caller
  have popped := trim_above (.inferred k) [] caller
  simp only [List.nil_append,List.cons_append] at start pushed popped
  cases later <;> simp [cut,scan,atReturn,tick,member1,member2,start,pushed,popped,lookup,store]

theorem fresh_leaf_segment [DecidableEq H] (points : List (Snapshot C H))
    (caller : List (Slot C H)) (q : Request C H) (initial : Table H) (k : H)
    (observed : points = [⟨.infer q,frameNames caller⟩,
      ⟨.inferred k,remember.name :: frameNames caller⟩,⟨.inferred k,frameNames caller⟩])
    (missing : initial q.key = none) :
    leafCut points caller initial = some ⟨k,put initial q.key k,[⟨q,k⟩],[]⟩ ∧
    Invocation Handles.Compiled.operands DriverFlow.Compiled.program caller q initial
      ⟨.inferred k,caller,put initial q.key k⟩ [⟨q,k⟩] := by
  subst points
  have done := fresh_leaf_prefix caller q initial k [] missing
  exact ⟨done,cut_sound rfl done⟩

#print axioms cut_sound
#print axioms cut_cache
#print axioms fresh_leaf_segment

end Omega.DriverFlow.ObservedInvocation
