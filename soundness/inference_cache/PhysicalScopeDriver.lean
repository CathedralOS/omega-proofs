import PhysicalScopeCompleteness

namespace Omega.Strengthening.Runtime.PhysicalScopeDriver
open ArenaGrants ScopeHistory ScopeSession PhysicalScopeReadback
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

structure Log (C : Type) where
  events : List (CallTrace.Event Key C Key)
  scopes : Edges → Edges → Prop

private def start : Log C := ⟨[],Eq⟩

-- The same scheduler tick supplies the term and its bindings. An open hit or
-- miss must produce a physical scope return. All other ticks retain the map.
private def tick (base xs : List Key) (st : Handles.State C Key) (rest : Log C) : Log C :=
  let events := CallTrace.event xs st
  ⟨events ++ rest.events,fun before final =>
    ∃ next, Returns base before (requests events) next ∧ rest.scopes next final⟩

abbrev Execution (base : List Key) (host : Host Key C Key) := LoggedExec host start (tick base)

private theorem requests_append (xs ys : List (CallTrace.Event Key C Key)) :
    requests (xs ++ ys) = requests xs ++ requests ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,requests]
    all_goals first | exact ih | (split <;> simp [ih])

private theorem joined (first : Returns base a xs b) (second : Returns base b ys c) :
    Returns base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next kept number physical _ ih => exact .next kept number physical (ih second)

private theorem separate {xs ys : List PhysicalScopeReadback.Request} (allCalls : Returns base a (xs ++ ys) b) :
    ∃ mid, Returns base a xs mid ∧ Returns base mid ys b := by
  induction xs generalizing a with
  | nil => exact ⟨_,.done,allCalls⟩
  | cons x xs ih =>
    cases allCalls with
    | next kept number physical tail =>
      obtain ⟨mid,left,right⟩ := ih tail
      exact ⟨mid,.next kept number physical left,right⟩

theorem captured {host : Host Key C Key} {s : Control Key C Key}
    (ran : Execution base host s final hist log) :
    CallTrace.Execution host s final hist log.events ∧
    ∀ {a b}, log.scopes a b → Returns base a (requests log.events) b := by
  induction ran with
  | done =>
    refine ⟨.done,?_⟩
    rintro a b rfl
    exact .done
  | issue _ ih => exact ⟨.issue ih.1,ih.2⟩
  | deliver x obs _ ih => exact ⟨.deliver x obs ih.1,ih.2⟩
  | tick step scopes _ ih =>
    refine ⟨.tick step scopes ih.1,?_⟩
    intro a b accepted
    obtain ⟨next,first,rest⟩ := accepted
    simp only [tick,requests_append]
    exact joined first (ih.2 rest)

theorem record {host : Host Key C Key} {s : Control Key C Key}
    (ran : CallTrace.Execution host s final hist events) (base : List Key) :
    ∃ log, Execution base host s final hist log ∧ log.events = events ∧
      ∀ {a b}, Returns base a (requests events) b → log.scopes a b := by
  induction ran with
  | done =>
    refine ⟨start,.done,rfl,?_⟩
    intro a b physical
    cases physical
    rfl
  | issue _ ih =>
    obtain ⟨log,parsed,agree,read⟩ := ih
    exact ⟨log,.issue parsed,agree,@read⟩
  | deliver x obs _ ih =>
    obtain ⟨log,parsed,agree,read⟩ := ih
    exact ⟨log,.deliver x obs parsed,agree,@read⟩
  | tick step scope _ ih =>
    obtain ⟨log,parsed,agree,read⟩ := ih
    refine ⟨_,.tick step scope parsed,?_,?_⟩
    · simp [tick,agree]
    · intro a b allCalls
      rw [requests_append] at allCalls
      obtain ⟨mid,localCalls,rest⟩ := separate allCalls
      exact ⟨mid,localCalls,read rest⟩

theorem completed {host : Host Key C Key} {s : Control Key C Key}
    (ran : Execution base host s final hist log) (physical : log.scopes [] edges) :
    RecordedScopes.replay base [] [] (RecordedScopes.calls log.events) = some edges := by
  obtain ⟨samples,checked⟩ := ((captured ran).2 physical).samples
  exact PhysicalScopeReadback.completed checked

#print axioms record
#print axioms captured
#print axioms completed
end Omega.Strengthening.Runtime.PhysicalScopeDriver
