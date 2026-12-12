/- A closed blocked subset can exist even while unrelated work runs.
   Each action has a list of enabling alternatives. One alternative
   suffices, but all its prerequisites must be met. An empty alternative
   is immediately enabled. An empty list of alternatives is unproved. -/
namespace Omega.Synchronization

variable {Action : Type}

def Closed (choices : Action → List (List Action)) (blocked : Action → Prop) : Prop :=
  ∀ action, blocked action → ∀ alternative ∈ choices action,
    ∃ dependency ∈ alternative, blocked dependency

def checkRanks (actions : List Action) (choices : Action → List (List Action))
    (rank : Action → Nat) : Bool :=
  actions.all fun action => (choices action).any fun alternative =>
    alternative.all fun dependency => decide (rank dependency < rank action)

theorem ranks_exclude_partial_deadlock
    {actions : List Action} {choices : Action → List (List Action)} {rank : Action → Nat}
    (accepted : checkRanks actions choices rank = true)
    {blocked : Action → Prop} (covered : ∀ action, blocked action → action ∈ actions)
    (closed : Closed choices blocked) : ∀ action, ¬ blocked action := by
  simp only [checkRanks, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at accepted
  have exclude : ∀ bound action, rank action < bound → ¬ blocked action := by
    intro bound
    induction bound with
    | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ bound ih =>
      intro action below stuck
      obtain ⟨alt, valid, smaller⟩ := accepted action (covered action stuck)
      obtain ⟨dep, needed, blockedDep⟩ := closed action stuck alt valid
      exact ih dep (Nat.lt_of_lt_of_le (smaller dep needed) (Nat.le_of_lt_succ below)) blockedDep
  exact fun action => exclude (rank action + 1) action (Nat.lt_succ_self _)

/- For a held lock, any one of the possible next holders might block it.
   Require every possible holder to have lower rank. -/
def checkLocks (locks : List Action) (holders : Action → List Action)
    (rank : Action → Nat) : Bool :=
  locks.all fun held => (holders held).all fun target => decide (rank target < rank held)

def LockClosure (holders : Action → List Action) (blocked : Action → Prop) : Prop :=
  ∀ held, blocked held → ∃ target ∈ holders held, blocked target

theorem lock_ranks_sound {locks : List Action} {holders : Action → List Action}
    {rank : Action → Nat} (accepted : checkLocks locks holders rank = true)
    {blocked : Action → Prop} (covered : ∀ held, blocked held → held ∈ locks)
    (closed : LockClosure holders blocked) : ∀ held, ¬ blocked held := by
  apply ranks_exclude_partial_deadlock (choices := fun held => [holders held])
    (rank := rank) _ covered
  · intro held stuck alternative member
    simp only [List.mem_singleton] at member
    subst alternative
    exact closed held stuck
  · simpa [checkRanks, checkLocks] using accepted

/- Self-hosted compact masks denote sets. Keep a pending lock precisely
   when at least one possible next holder is still pending. -/
def pendingAfter (holders : Action → List Action) (pending : Action → Bool) :
    Nat → Action → Bool
  | 0 => pending
  | rounds + 1 => fun held =>
    let previous := pendingAfter holders pending rounds
    previous held && (holders held).any previous

theorem lock_layers_sound {holders : Action → List Action}
    {pending : Action → Bool} {rounds : Nat}
    (accepted : ∀ held, pendingAfter holders pending rounds held = false)
    {blocked : Action → Prop} (covered : ∀ held, blocked held → pending held = true)
    (closed : LockClosure holders blocked) : ∀ held, ¬ blocked held := by
  have stays : ∀ count held, blocked held → pendingAfter holders pending count held = true := by
    intro count
    induction count with
    | zero => exact covered
    | succ count ih =>
      intro held stuck
      obtain ⟨target, member, alsoStuck⟩ := closed held stuck
      simp only [pendingAfter, Bool.and_eq_true, List.any_eq_true]
      exact ⟨ih held stuck, target, member, ih target alsoStuck⟩
  intro held stuck
  exact Bool.false_ne_true ((accepted held).symm.trans (stays rounds held stuck))

/- A schedule is a certificate for monotone dependencies only. Once an
   event is enabled, running another event cannot withdraw its evidence.
   This excludes locks, consumable permits, and resettable signals. -/
def replay [DecidableEq Action] (choices : Action → List (List Action))
    (done : List Action) : List Action → Bool
  | [] => true
  | action :: rest =>
    ((choices action).any fun alternative =>
      alternative.all fun dependency => done.contains dependency) &&
    replay choices (action :: done) rest

theorem monotone_replay_sound [DecidableEq Action] {choices : Action → List (List Action)}
    {done schedule : List Action} (accepted : replay choices done schedule = true)
    {blocked : Action → Prop} (initial : ∀ action ∈ done, ¬ blocked action)
    (closed : Closed choices blocked) : ∀ action ∈ schedule, ¬ blocked action := by
  induction schedule generalizing done with
  | nil => simp
  | cons action rest ih =>
    simp only [replay, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
      List.contains_iff_mem] at accepted
    obtain ⟨⟨alt, valid, enabled⟩, remaining⟩ := accepted
    have free : ¬ blocked action := by
      intro stuck
      obtain ⟨dep, member, blockedDep⟩ := closed action stuck alt valid
      exact initial dep (enabled dep member) blockedDep
    have next : ∀ item ∈ action :: done, ¬ blocked item := by
      simp only [List.forall_mem_cons]
      exact ⟨free, initial⟩
    exact List.forall_mem_cons.mpr ⟨free, ih remaining next⟩

-- An alternative backed by a seed breaks the cycle. A joint requirement does not.
example : replay (fun _ : Nat => [[1], [2]]) [2] [1, 0] = true := by decide
example : replay (fun _ : Nat => [[1, 2]]) [2] [1, 0] = false := by decide
example : checkRanks [0] (fun _ => []) (fun _ => 0) = false := by decide

end Omega.Synchronization

#print axioms Omega.Synchronization.ranks_exclude_partial_deadlock
#print axioms Omega.Synchronization.lock_ranks_sound
#print axioms Omega.Synchronization.lock_layers_sound
#print axioms Omega.Synchronization.monotone_replay_sound
