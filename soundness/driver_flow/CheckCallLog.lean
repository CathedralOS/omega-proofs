import CheckFormed

namespace Omega.DriverFlow.CheckCallLog
open CheckFormed

abbrev Infer (S H : Type) := S → List H → H → Option (H × S)

structure Record (S H : Type) where
  initial : S
  bindings : List H
  term : H
  returned : H
  final : S

def Record.replays (f : Infer S H) (r : Record S H) : Prop :=
  f r.initial r.bindings r.term = some (r.returned,r.final)

def replaceInfer (p : Ops S H L) (f : Infer S H) : Ops S H L := {p with infer := f}

private def keep (result : Option (A × S)) (past : List (Record S H)) :=
  result.map fun (a,t) => (a,t,past)

-- Only inference emits an event. Other primitive calls preserve the log
-- while forwarding their actual return values and state transitions.
def recorded (p : Ops S H L) : Ops (S × List (Record S H)) H L where
  infer := fun (s,past) xs h => (p.infer s xs h).map fun (k,t) => (k,t,⟨s,xs,h,k,t⟩::past)
  sort := fun (s,past) xs h k => keep (p.sort s xs h k) past
  row := fun (s,_) h => p.row s h
  head := fun (s,past) xs h => keep (p.head s xs h) past
  insert := fun (s,past) l => keep (p.insert s l) past
  structural := fun (s,_) a d => p.structural s a d
  compare := fun (s,past) xs a d c => keep (p.compare s xs a d c) past

private structure Cert (original : Infer S H) (source : Option (A × S)) (logged : List (Record S H) → Option (A × S × List (Record S H)))
    (alternative : Infer S H → Option (A × S)) : Prop where
  onReturn : ∀ {a s}, source = some (a,s) → ∃ entries : List (Record S H),
    (∀ r ∈ entries, r.replays original) ∧ (∀ past, logged past = some (a,s,entries.reverse ++ past)) ∧
    ∀ f, (∀ r ∈ entries, r.replays f) → alternative f = some (a,s)

  erase : ∀ {past a s log}, logged past = some (a,s,log) → source = some (a,s)

private theorem unchanged {original : Infer S H} (op : Option (A × S)) :
    Cert original op (keep (H:=H) op) (fun _ => op) := by
  constructor
  · intro a s done
    exact ⟨[],by simp,fun _ => by simp [keep,done],fun _ _ => done⟩
  · intro past a s log done
    obtain ⟨⟨k,t⟩,src,eq⟩ := Option.map_eq_some_iff.mp done
    cases eq
    exact src

private theorem terminal {original : Infer S H} (a : A) (s : S) :
    Cert original (some (a,s)) (fun (past : List (Record S H)) => some (a,s,past)) (fun _ => some (a,s)) :=
  unchanged _

private theorem refusing {original : Infer S H} {replacement : Infer S H → Option (A × S)} :
    Cert original none (fun _ => none) replacement := ⟨(fun h => nomatch h),(fun h => nomatch h)⟩

private theorem inference (p : Ops S H L) (s : S) (xs : List H) (h : H) :
    Cert p.infer (p.infer s xs h) (fun past => (recorded p).infer (s,past) xs h)
      (fun f => f s xs h) := by
  constructor
  · intro k t done
    refine ⟨[⟨s,xs,h,k,t⟩],?_,fun _ => by simp [recorded,done],fun f returns => ?_⟩
    · intro r mem
      cases List.mem_singleton.mp mem
      exact done
    · exact returns _ (List.mem_singleton_self _)
  · intro past k t log done
    obtain ⟨⟨a,b⟩,src,eq⟩ := Option.map_eq_some_iff.mp done
    cases eq
    exact src

private theorem sequence
    {op : Option (A × S)} {logOp : List (Record S H) → Option (A × S × List (Record S H))}
    {altOp : Infer S H → Option (A × S)}
    {cont : A × S → Option (B × S)}
    {logCont : A × (S × List (Record S H)) → Option (B × S × List (Record S H))}
    {altCont : Infer S H → A × S → Option (B × S)}
    {original : Infer S H} (first : Cert original op logOp altOp)
    (later : ∀ a s, Cert original (cont (a,s)) (fun past => logCont (a,s,past)) (fun f => altCont f (a,s))) :
    Cert original (op.bind cont) (fun past => (logOp past).bind logCont)
      (fun f => (altOp f).bind (altCont f)) := by
  constructor
  · intro b t ok
    obtain ⟨⟨a,s⟩,one,two⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs,actual₁,logged₁,replay₁⟩ := first.onReturn one
    obtain ⟨ys,actual₂,logged₂,replay₂⟩ := (later a s).onReturn two
    refine ⟨xs ++ ys,fun r mem => (List.mem_append.mp mem).elim (actual₁ r) (actual₂ r),fun past => ?_,fun f agree => ?_⟩
    · simp only [logged₁,Option.bind_some,logged₂,List.reverse_append,List.append_assoc]
    · exact Option.bind_eq_some_iff.mpr ⟨(a,s),
        replay₁ f (fun r mem => agree r (List.mem_append_left _ mem)),
        replay₂ f (fun r mem => agree r (List.mem_append_right _ mem))⟩
  · intro past b t log done
    obtain ⟨⟨a,s,mid⟩,one,two⟩ := Option.bind_eq_some_iff.mp done
    exact Option.bind_eq_some_iff.mpr ⟨(a,s),first.erase one,(later a s).erase two⟩

private theorem step_cert (p : Ops S H L)
    {child : List H → H → H → S → Option (Outcome H × S)}
    {logChild : List H → H → H → S × List (Record S H) → Option (Outcome H × S × List (Record S H))}
    {altChild : Infer S H → List H → H → H → S → Option (Outcome H × S)}
    (nested : ∀ xs w e s, Cert p.infer (child xs w e s) (fun past => logChild xs w e (s,past))
      (fun f => altChild f xs w e s)) (xs : List H) (w e : H) (s : S) :
    Cert p.infer (step p child xs w e s) (fun past => step (recorded p) logChild xs w e (s,past))
      (fun f => step (replaceInfer p f) (altChild f) xs w e s) := by
  unfold step
  apply sequence (inference p s xs e)
  intro goalType s₁ <;> try dsimp only
  apply sequence (unchanged (p.sort s₁ xs e goalType))
  intro goalSort s₂ <;> try dsimp only
  dsimp only [recorded,replaceInfer]
  cases witnessRow : p.row s₂ w with
  | none => exact refusing
  | some row =>
    cases row <;> dsimp only
    all_goals first
      | (apply sequence (unchanged (p.insert s₂ goalSort)); intro c s₃ <;> try dsimp only
         apply sequence (inference p s₃ xs w); intro actual s₄ <;> try dsimp only
         apply sequence (unchanged (p.compare s₄ xs actual e c)); intro yes s₅ <;> try dsimp only
         cases yes <;> exact terminal _ _)
      | skip
    rename_i a b
    apply sequence (unchanged (p.head s₂ xs e))
    intro head s₃ <;> try dsimp only
    cases headRow : p.row s₃ head with
    | none => exact refusing
    | some ty =>
      cases ty <;> dsimp only
      all_goals first
        | (apply sequence (unchanged (p.insert s₃ goalSort)); intro c s₄ <;> try dsimp only
           apply sequence (inference p s₄ xs w); intro actual s₅ <;> try dsimp only
           apply sequence (unchanged (p.compare s₅ xs actual e c)); intro yes s₆ <;> try dsimp only
           cases yes <;> exact terminal _ _)
        | skip
      rename_i d cod
      apply sequence (inference p s₃ xs d)
      intro dt s₄ <;> try dsimp only
      apply sequence (unchanged (p.sort s₄ xs d dt))
      intro dl s₅ <;> try dsimp only
      apply sequence (unchanged (p.insert s₅ dl))
      intro c s₆ <;> try dsimp only
      by_cases eq : p.structural s₆ a d = true
      · simp only [eq,↓reduceIte]
        apply sequence (unchanged (p.compare s₆ xs a d c))
        intro yes st <;> try dsimp only
        cases yes with
        | false => exact terminal _ _
        | true =>
          apply sequence (nested (xs ++ [a]) b cod st)
          intro result after <;> try dsimp only
          cases result <;> exact terminal _ _
      · simp only [Bool.eq_false_iff.mpr eq,Bool.false_eq_true,↓reduceIte]
        apply sequence (nested xs a c s₆)
        intro result st <;> try dsimp only
        cases result with
        | mismatch => exact terminal _ _
        | checked ctx =>
          apply sequence (unchanged (p.compare st ctx a d c))
          intro yes next <;> try dsimp only
          cases yes with
          | false => exact terminal _ _
          | true =>
            apply sequence (nested (ctx ++ [a]) b cod next)
            intro out last <;> try dsimp only
            cases out <;> exact terminal _ _

private theorem run_cert (p : Ops S H L) (depth : Nat) (xs : List H) (w goal : H) (start : S) :
    Cert p.infer (run p depth xs w goal start) (fun past => run (recorded p) depth xs w goal (start,past))
      (fun f => run (replaceInfer p f) depth xs w goal start) := by
  induction depth generalizing xs w goal start with
  | zero => exact refusing
  | succ n ih => exact step_cert p ih xs w goal start

-- The returned list is chronological, including inference calls made by
-- nested checks. A failed primitive has no completed outcome to replay.
def check (p : Ops S H L) (depth : Nat) (xs : List H) (w goal : H) (start : S) :
    Option (Outcome H × S × List (Record S H)) :=
  (run (recorded p) depth xs w goal (start,[])).map fun (out,last,back) => (out,last,back.reverse)

theorem erase_check {p : Ops S H L} (logged : check p depth xs w goal start = some (out,last,calls)) :
    run p depth xs w goal start = some (out,last) := by
  obtain ⟨⟨v,t,back⟩,ran,eq⟩ := Option.map_eq_some_iff.mp logged
  cases eq
  exact (run_cert p depth xs w goal start).erase ran

theorem record_check {p : Ops S H L} (done : run p depth xs w goal start = some (out,last)) :
    ∃ calls, check p depth xs w goal start = some (out,last,calls) ∧
      (∀ r ∈ calls, r.replays p.infer) ∧
      ∀ f, (∀ r ∈ calls, r.replays f) → run (replaceInfer p f) depth xs w goal start = some (out,last) := by
  obtain ⟨calls,observed,ran,repeatable⟩ := (run_cert p depth xs w goal start).onReturn done
  exact ⟨calls,by simp [check,ran],observed,repeatable⟩

theorem actual_calls {p : Ops S H L} (logged : check p depth xs w goal start = some (out,last,calls)) :
    ∀ r ∈ calls, r.replays p.infer := by
  obtain ⟨recordedCalls,observed,actual,_⟩ := record_check (erase_check logged)
  have same : recordedCalls = calls := congrArg (fun pair => pair.2.2) (Option.some.inj (observed.symm.trans logged))
  exact same ▸ actual

theorem replay_check {p : Ops S H L} (logged : check p depth xs w goal start = some (out,last,calls))
    (infer : Infer S H) (agree : ∀ r ∈ calls, r.replays infer) :
    run (replaceInfer p infer) depth xs w goal start = some (out,last) := by
  obtain ⟨recordedCalls,observed,_,repeatable⟩ := record_check (erase_check logged)
  have same : recordedCalls = calls := congrArg (fun pair => pair.2.2) (Option.some.inj (observed.symm.trans logged))
  exact repeatable infer (same ▸ agree)

namespace Example

private def ops : Ops Nat Nat Nat where
  infer s _ h := some (h+100,s+1)
  sort s _ _ _ := some (0,s+1)
  row _ h := some (match h with | 9 => .lam 1 2 | 40 => .pi 1 3 | _ => .const)
  head s _ h := if h = 4 then some (40,s+1) else none
  insert s _ := some (5,s+1)
  structural _ a d := a == d
  compare s _ _ _ _ := some (true,s+1)

private def calls : List (Record Nat Nat) :=
  [⟨0,[],4,104,1⟩,⟨3,[],1,101,4⟩,⟨7,[1],3,103,8⟩,⟨10,[1],2,102,11⟩]

private theorem logged :
    check ops 2 [] 9 4 0 = some (.checked [],12,calls) := rfl

-- This substitute is defined solely at the four reached inputs. In particular,
-- submission of the body with the outer bindings instead of its binder refuses.
private def finite : Infer Nat Nat := fun s xs h =>
  if [(0,[],4),(3,[],1),(7,[1],3),(10,[1],2)].contains (s,xs,h) then some (h+100,s+1) else none

theorem finite_replay :
    run (replaceInfer ops finite) 2 [] 9 4 0 = some (.checked [],12) ∧
      finite 10 [] 2 = none ∧ ops.infer 10 [] 2 = some (102,11) := by
  refine ⟨replay_check logged finite ?_,rfl,rfl⟩
  intro r mem
  simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> rfl

-- Relocating only the last call to the parent scope fails in the nested body.
private def relocated : Infer Nat Nat := fun s xs h =>
  if s = 10 then (if xs.isEmpty then some (h+100,s+1) else none) else finite s xs h

example : run (replaceInfer ops relocated) 2 [] 9 4 0 = none := rfl

end Example

#print axioms Example.finite_replay
#print axioms record_check
#print axioms erase_check
#print axioms actual_calls
#print axioms replay_check
end Omega.DriverFlow.CheckCallLog
