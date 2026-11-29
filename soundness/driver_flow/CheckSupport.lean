import CheckFormed

namespace Omega.DriverFlow.CheckSupport
open CheckFormed

inductive Action (H L : Type) where
  | infer (bindings : List H) (term : H)
  | sort (bindings : List H) (term inferred : H)
  | head (bindings : List H) (term : H)
  | insert (level : L)
  | compare (bindings : List H) (left right carrier : H)

def Action.Result : Action H L → Type
  | .infer .. | .head .. | .insert .. => H
  | .sort .. => L
  | .compare .. => Bool

def Action.eval (a : Action H L) (p : Ops S H L) (s : S) : Option (a.Result × S) :=
  match a with
  | .infer xs h => p.infer s xs h
  | .sort xs h k => p.sort s xs h k
  | .head xs h => p.head s xs h
  | .insert l => p.insert s l
  | .compare xs a d c => p.compare s xs a d c

structure Call (S H L : Type) where
  before : S
  action : Action H L
  result : action.Result
  after : S

def Call.Ran (c : Call S H L) (p : Ops S H L) : Prop :=
  c.action.eval p c.before = some (c.result,c.after)

def Call.Replays (c : Call S H L) (q : Ops T H L) (R : S → T → Prop) : Prop :=
  ∀ t, R c.before t → ∃ u, c.action.eval q t = some (c.result,u) ∧ R c.after u

structure Readers (p : Ops S H L) (q : Ops T H L) (R : S → T → Prop) : Prop where
  row : ∀ {s t}, R s t → ∀ h, q.row t h = p.row s h
  structural : ∀ {s t}, R s t → ∀ a d, q.structural t a d = p.structural s a d

private def push (p : Ops S H L) (a : Action H L) (st : S × List (Call S H L)) :
    Option (a.Result × S × List (Call S H L)) :=
  (a.eval p st.1).map fun (v,t) => (v,t,⟨st.1,a,v,t⟩ :: st.2)

def recorded (p : Ops S H L) : Ops (S × List (Call S H L)) H L where
  infer := fun st xs h => push p (.infer xs h) st
  sort := fun st xs h k => push p (.sort xs h k) st
  head := fun st xs h => push p (.head xs h) st
  insert := fun st l => push p (.insert l) st
  compare := fun st xs a d c => push p (.compare xs a d c) st
  row := fun st => p.row st.1
  structural := fun st => p.structural st.1

private theorem recorded_eval (p : Ops S H L) (a : Action H L) (st : S × List (Call S H L)) :
    a.eval (recorded p) st = push p a st := by cases a <;> rfl

private theorem recorded_readers (p : Ops S H L) :
    Readers p (recorded p) (fun s t => s = t.1) where
  row := by rintro _ _ rfl _; rfl
  structural := by rintro _ _ rfl _ _; rfl

-- The certificate names its calls before any replay state type or relation has
-- been chosen. Appending the two lists preserves even repeated occurrences.
private def FiniteCalls (p : Ops S H L) (start : S) (raw : Option (A × S))
    (target : {T : Type} → Ops T H L → T → Option (A × T)) : Prop :=
  ∀ {a last}, raw = some (a,last) → ∃ calls : List (Call S H L),
    (∀ c ∈ calls, c.Ran p) ∧
    (∀ past, target (recorded p) (start,past) = some (a,last,calls.reverse ++ past)) ∧
    ∀ {T} (q : Ops T H L) (R : S → T → Prop), Readers p q R →
      (∀ c ∈ calls, c.Replays q R) → ∀ t, R start t →
        ∃ u, target q t = some (a,u) ∧ R last u

private theorem pure_call (p : Ops S H L) (s : S) (a : A) :
    FiniteCalls p s (some (a,s)) (fun _ t => some (a,t)) := by
  rintro _ _ ⟨⟩
  exact ⟨[],by simp,fun _ => rfl,fun _ _ _ _ t related => ⟨t,rfl,related⟩⟩

private theorem absent_call (target : {T : Type} → Ops T H L → T → Option (A × T)) :
    FiniteCalls p s none target := by rintro _ _ ⟨⟩

private theorem action_call (p : Ops S H L) (s : S) (a : Action H L) :
    FiniteCalls p s (a.eval p s) (fun q t => a.eval q t) := by
  intro v after done
  let c : Call S H L := ⟨s,a,v,after⟩
  refine ⟨[c],?_,?_,?_⟩
  · intro r mem
    cases List.mem_singleton.mp mem
    exact done
  · intro past
    change a.eval (recorded p) (s,past) = _
    rw [recorded_eval]
    simp [push,done,c]
  · intro T q R _ replay t related
    exact replay c (List.mem_singleton_self _) t related

private theorem seq_call {raw : Option (A × S)}
    {target : {T : Type} → Ops T H L → T → Option (A × T)}
    {rawNext : A × S → Option (B × S)}
    {targetNext : {T : Type} → Ops T H L → A × T → Option (B × T)}
    (first : FiniteCalls p start raw target)
    (rest : ∀ a s, FiniteCalls p s (rawNext (a,s)) (fun q t => targetNext q (a,t))) :
    FiniteCalls p start (raw.bind rawNext) (fun q t => (target q t).bind (targetNext q)) := by
  intro b last done
  obtain ⟨⟨a,s⟩,returned,completed⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨left,ranLeft,recordLeft,replayLeft⟩ := first returned
  obtain ⟨right,ranRight,recordRight,replayRight⟩ := rest a s completed
  refine ⟨left ++ right,?_,?_,?_⟩
  · intro c mem
    exact (List.mem_append.mp mem).elim (ranLeft c) (ranRight c)
  · intro past
    change (target (recorded p) (start,past)).bind (targetNext (recorded p)) = _
    have leftLog : target (recorded p) (start,past) = some (a,s,left.reverse ++ past) := recordLeft past
    rw [leftLog]
    simpa only [Option.bind_some,List.reverse_append,List.append_assoc] using
      recordRight (left.reverse ++ past)
  · intro T q R readers replay t related
    obtain ⟨middle,firstRun,relatedMiddle⟩ := replayLeft q R readers
      (fun c mem => replay c (List.mem_append_left _ mem)) t related
    obtain ⟨u,lastRun,relatedLast⟩ := replayRight q R readers
      (fun c mem => replay c (List.mem_append_right _ mem)) middle relatedMiddle
    exact ⟨u,by simpa [firstRun] using lastRun,relatedLast⟩

private def fallback (p : Ops S H L) (xs : List H) (w goal : H) (level : L)
    (s : S) : Option (Outcome H × S) := do
  let (carrier,s) ← p.insert s level
  let (ty,s) ← p.infer s xs w
  let (yes,s) ← p.compare s xs ty goal carrier
  if yes then some (.checked (xs.take xs.length),s) else some (.mismatch goal ty,s)

private theorem fallback_calls (p : Ops S H L) :
    FiniteCalls p start (fallback p xs w goal level start) (fun q => fallback q xs w goal level) := by
  unfold fallback
  apply seq_call (action_call p start (.insert level))
  intro carrier s
  apply seq_call (action_call p s (.infer xs w))
  intro ty t
  apply seq_call (action_call p t (.compare xs ty goal carrier))
  intro yes u
  cases yes <;> exact pure_call _ _ _


private theorem target_congr {raw : Option (A × S)}
    {before after : {T : Type} → Ops T H L → T → Option (A × T)}
    (agree : ∀ {T} (q : Ops T H L) (R : S → T → Prop), Readers p q R →
      ∀ t, R s t → before q t = after q t)
    (support : FiniteCalls p s raw after) : FiniteCalls p s raw before := by
  intro a last done
  obtain ⟨calls,ran,log,replay⟩ := support done
  refine ⟨calls,ran,?_,?_⟩
  · intro past
    exact (agree _ _ (recorded_readers p) (s,past) rfl).trans (log past)
  intro T q R readers moves t related
  obtain ⟨u,ok,endRel⟩ := replay q R readers moves t related
  exact ⟨u,(agree q R readers t related).trans ok,endRel⟩

attribute [local irreducible] FiniteCalls

private theorem step_calls (p : Ops S H L)
    {child : {T : Type} → Ops T H L → List H → H → H → T → Option (Outcome H × T)}
    (children : ∀ xs w goal s, FiniteCalls p s (child p xs w goal s) (fun q => child q xs w goal)) :
    FiniteCalls p start (step p (child p) xs w goal start)
      (fun q => step q (child q) xs w goal) := by
  unfold step
  apply seq_call (action_call p start (.infer xs goal))
  intro goalType s₁
  apply seq_call (action_call p s₁ (.sort xs goal goalType))
  intro goalSort s₂
  dsimp only
  cases found : p.row s₂ w with
  | none => exact absent_call _
  | some row =>
    cases row <;> dsimp only
    all_goals
      apply target_congr
      · intro T q R readers t related
        rw [readers.row related w, found]
    all_goals first | exact fallback_calls p | skip
    rename_i annotation body
    apply seq_call (action_call p s₂ (.head xs goal))
    intro exposed s₃
    dsimp only
    cases exposedRow : p.row s₃ exposed with
    | none => exact absent_call _
    | some row =>
      cases row <;> dsimp only
      all_goals
        apply target_congr
        · intro T q R readers t related
          rw [readers.row related exposed, exposedRow]
      all_goals first | exact fallback_calls p | skip
      rename_i domain fiber
      apply seq_call (action_call p s₃ (.infer xs domain))
      intro ty s₄
      apply seq_call (action_call p s₄ (.sort xs domain ty))
      intro level s₅
      apply seq_call (action_call p s₅ (.insert level))
      intro carrier s₆
      dsimp only
      cases same : p.structural s₆ annotation domain
      all_goals
        apply target_congr
        · intro T q R readers t related
          rw [readers.structural related annotation domain, same]
      case true.support =>
        apply seq_call (action_call p s₆ (.compare xs annotation domain carrier))
        intro yes t
        cases yes with
        | false => exact pure_call _ _ _
        | true =>
          apply seq_call (children _ _ _ _)
          intro result u
          cases result <;> exact pure_call _ _ _
      case false.support =>
        apply seq_call (children _ _ _ _)
        intro result t
        cases result with
        | mismatch => exact pure_call _ _ _
        | checked ctx =>
          apply seq_call (action_call p t (.compare ctx annotation domain carrier))
          intro yes u
          cases yes with
          | false => exact pure_call _ _ _
          | true =>
            apply seq_call (children _ _ _ _)
            intro result v
            cases result <;> exact pure_call _ _ _

private theorem run_calls (p : Ops S H L) (depth : Nat) (xs : List H) (w goal : H) (s : S) :
    FiniteCalls p s (run p depth xs w goal s) (fun q => run q depth xs w goal) := by
  induction depth generalizing xs w goal s with
  | zero => exact absent_call _
  | succ n ih => exact step_calls (child := fun q => run q n) p ih

attribute [local semireducible] FiniteCalls

-- A completed check determines a finite chronological record independently
-- of the later choice of replay operations, state space or relation.
theorem run_recorded_support (p : Ops S H L)
    (done : run p depth xs w goal start = some (out,last)) :
    ∃ calls : List (Call S H L), (∀ c ∈ calls, c.Ran p) ∧
      (∀ past, run (recorded p) depth xs w goal (start,past) =
        some (out,last,calls.reverse ++ past)) ∧
      ∀ {T} (q : Ops T H L) (R : S → T → Prop), Readers p q R →
        (∀ c ∈ calls, c.Replays q R) → ∀ t, R start t →
          ∃ u, run q depth xs w goal t = some (out,u) ∧ R last u :=
  run_calls p depth xs w goal start done

theorem run_support (p : Ops S H L) (done : run p depth xs w goal start = some (out,last)) :
    ∃ calls : List (Call S H L), (∀ c ∈ calls, c.Ran p) ∧
      ∀ {T} (q : Ops T H L) (R : S → T → Prop), Readers p q R →
        (∀ c ∈ calls, c.Replays q R) → ∀ t, R start t →
          ∃ u, run q depth xs w goal t = some (out,u) ∧ R last u := by
  obtain ⟨calls,ran,_,replay⟩ := run_recorded_support p done
  exact ⟨calls,ran,replay⟩

#print axioms run_recorded_support
#print axioms run_support

end Omega.DriverFlow.CheckSupport
