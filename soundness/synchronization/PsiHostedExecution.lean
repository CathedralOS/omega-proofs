import PsiHostedAdmission

namespace Omega.Synchronization.Compiler.Hosted

open Serial

-- The receiver supplies the expected entry independently of the current
-- frame. For a shared image this is the authorized test selection.
structure Request where
  bytes : ByteArray
  entry : Nat

def install (rules : Policy) (request : Request) (p : Installation)
    (live : Nat → Bool) : Option Invocation :=
  if request.entry = p.entry then prepare rules request.bytes p live else none

-- The execution relation reads only the actual installed bodies. It has
-- no live-set filter on a call, return, pause, resume or row selection.
-- The overapproximation permits arbitrary recursion and any row in the
-- current body. The pending stack is private to this installation.
inductive Execution (rules : Policy) (q : Request) (p : Installation)
    (live : Nat → Bool) (env : Environment) : List Nat → State → Prop where
  | start {v} : install rules q p live = some v →
      Execution rules q p live env [p.entry] .running
  | call {b tail target} : Execution rules q p live env (b.id :: tail) .running →
      b ∈ p.bodies → target ∈ b.calls →
      Execution rules q p live env (target :: b.id :: tail) .running
  | indirect {b tail target} : Execution rules q p live env (b.id :: tail) .running →
      b ∈ p.bodies → (111,10) ∈ b.rows → target ∈ p.bodies → target.candidate = true →
      Execution rules q p live env (target.id :: b.id :: tail) .running
  | transfer {b tail target} : Execution rules q p live env (b.id :: tail) .running →
      b ∈ p.bodies → target ∈ b.calls →
      Execution rules q p live env (target :: tail) .running
  | leave {callee caller rest} :
      Execution rules q p live env (callee :: caller :: rest) .running →
      Execution rules q p live env (caller :: rest) .running
  | row {b tail r s} : Execution rules q p live env (b.id :: tail) .running →
      b ∈ p.bodies → r ∈ b.rows → targets env (decode r) s →
      Execution rules q p live env (b.id :: tail) s
  | pause {stack} : Execution rules q p live env stack .running →
      Execution rules q p live env stack .paused
  | resume {stack} : Execution rules q p live env stack .paused →
      Execution rules q p live env stack .running
  | poll {stack s} : Execution rules q p live env stack .outside →
      env.descriptor s → Execution rules q p live env stack s

variable {rules : Policy} {q : Request} {p : Installation} {live : Nat → Bool}
  {env : Environment} {stack : List Nat} {s : State}

theorem policy_reviewed : review reviewed = true := by decide

theorem execution_admitted (path : Execution rules q p live env stack s) :
    q.bytes = p.bytes ∧ q.entry = p.entry ∧ check rules p live = true := by
  induction path with
  | start ok =>
    unfold install at ok
    split at ok
    next selected =>
      obtain ⟨same, _, bytes, checked⟩ := identity ok
      exact ⟨same ▸ bytes, selected, checked⟩
    next => contradiction
  | _ => assumption

-- Check the same root comparison and preparation as the five-input
-- independent replay. No trace or preselected live frame is required.
theorem launch_iff :
    Execution rules q p live env [p.entry] .running ↔
      q.entry = p.entry ∧ q.bytes = p.bytes ∧ check rules p live = true := by
  constructor
  · intro path
    obtain ⟨bytes, entry, ok⟩ := execution_admitted path
    exact ⟨entry, bytes, ok⟩
  · rintro ⟨entry, bytes, ok⟩
    exact .start (v := ⟨p,live⟩) (by simp [install, entry, prepare, bytes, ok])

theorem stack_refines (table : review rules = true)
    (path : Execution rules q p live env stack s) :
    (∀ id ∈ stack, Called p.entry p.bodies id) ∧
    Reachable env (selected p.bodies live) s := by
  have ok := refines table (execution_admitted path).2.2
  induction path with
  | start _ => exact ⟨by simp [Called.start], .start⟩
  | call _ body edge ih =>
    refine ⟨?_, ih.2⟩
    intro id mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .call (ih.1 _ (by simp)) body edge
    · exact ih.1 _ rest
  | indirect _ body occurrence target marked ih =>
    refine ⟨?_, ih.2⟩
    intro id mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .indirect (ih.1 _ (by simp)) body occurrence target marked
    · exact ih.1 _ rest
  | transfer _ body edge ih =>
    refine ⟨?_, ih.2⟩
    intro id mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .call (ih.1 _ (by simp)) body edge
    · exact ih.1 _ (List.mem_cons_of_mem _ rest)
  | leave _ ih => exact ⟨fun _ mem => ih.1 _ (List.mem_cons_of_mem _ mem), ih.2⟩
  | @row b _ _ _ _ body occurrence result ih =>
    have active := included ok (ih.1 b.id (by simp))
    exact ⟨ih.1, .next ih.2 (.execute (List.mem_flatMap.mpr
      ⟨_, List.mem_filter.mpr ⟨body,active⟩, occurrence⟩) result)⟩
  | pause _ ih => exact ⟨ih.1, .next ih.2 .pause⟩
  | resume _ ih => exact ⟨ih.1, .next ih.2 .resume⟩
  | poll _ reply ih => exact ⟨ih.1, .next ih.2 (.poll reply)⟩

theorem hosted_deadlock_free (table : review rules = true)
    (path : Execution rules q p live env stack s) :
    q.bytes = p.bytes ∧ q.entry = p.entry ∧ s ≠ .internal ∧ s ≠ .reentered := by
  obtain ⟨bytes, entry, ok⟩ := execution_admitted path
  exact ⟨bytes, entry,
    (graph_safe (refines table ok) env (stack_refines table path).2).2⟩

-- Contracts and descriptor indices can depend on the caller. Even a
-- widened contract can only succeed by selecting a machine from this
-- installation. Missing or invalid descriptors stop locally.
theorem catalog_successor {b : Body} {tail : List Nat}
    (path : Execution rules q p live env (b.id :: tail) .running)
    (body : b ∈ p.bodies) (site : (111,10) ∈ b.rows)
    (index : Nat) (valid : Bool) :
    match if valid then p.descriptors[index]? else none with
    | some id => Execution rules q p live env (id :: b.id :: tail) .running
    | none => Execution rules q p live env (b.id :: tail) .finished := by
  have admitted := (execution_admitted path).2.2
  have h := ((Bool.and_eq_true _ _).mp admitted).1
  have closed : localCatalog p.bodies p.descriptors = true := by
    rcases (Bool.or_eq_true _ _).mp h with none | present
    · have found : computed b = true := List.any_eq_true.mpr ⟨_, site, rfl⟩
      have missing := List.all_eq_true.mp none b body
      simp [found] at missing
    · exact present
  split
  next id selected =>
    split at selected
    · have member := List.mem_of_getElem? selected
      have found := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp closed).2 id member
      obtain ⟨t, target, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp found)
      exact .indirect path body site (List.mem_filter.mp target).1 (List.mem_filter.mp target).2
    · contradiction
  next => exact .row path body site (Or.inr rfl)

-- Any local access selected by the installed machine, including either
-- compare-exchange outcome or rejection before touching a resident slot,
-- has a successor under the same entry and byte identity.
theorem atomic_successor {b : Body} {tail : List Nat} {a : Access}
    (path : Execution rules q p live env (b.id :: tail) .running)
    (body : b ∈ p.bodies) (site : (a.tag, 9) ∈ b.rows)
    (slot : Serial.Slot) (valid : Bool) (expected value : Nat) (modify : Nat → Nat) :
    let s := accessState (dispatch slot valid a expected value modify)
    Execution rules q p live env (b.id :: tail) s ∧
      s ≠ .internal ∧ s ≠ .outside ∧ s ≠ .reentered := by
  have h := access_refines env slot valid a expected value modify
  exact ⟨.row path body site h.1, h.2⟩

#print axioms catalog_successor
#print axioms atomic_successor
#print axioms policy_reviewed
#print axioms launch_iff
#print axioms execution_admitted
#print axioms stack_refines
#print axioms hosted_deadlock_free

end Omega.Synchronization.Compiler.Hosted
