import PsiNested

namespace Omega.Synchronization.Psi.Nested

-- An IRQ site identifies the handler's first lock. Delivery is optional
-- at this exact point. Suspended activations keep all their resources.
def handlerFor (x : Nat) : Code → Bool
  | .acquire y _ => x == y
  | _ => false

-- A child may see signals already sent, but cannot release caller holds.
-- Resume must verify even without publications the child might make.
def verify (rank : Nat → Nat) (outer held sent : List Nat) : Code → Bool
  | .ret => held.isEmpty
  | .acquire x k =>
    (held ++ outer).all (fun prior => decide (rank x < rank prior)) &&
    verify rank outer (x :: held) sent k
  | .release x k =>
    held.contains x && verify rank outer (held.erase x) sent k
  | .publish x k => verify rank outer held (x :: sent) k
  | .wait x k => sent.contains x && verify rank outer held sent k
  | .attempt x yes no =>
    !(held ++ outer).contains x && verify rank outer (x :: held) sent yes &&
    verify rank outer held sent no
  | .callback _ body resume =>
    verify rank (held ++ outer) [] sent body && verify rank outer held sent resume
  | .irq x handler resume =>
    handlerFor x handler && verify rank (held ++ outer) [] sent handler &&
    verify rank outer held sent resume

variable {n : Nat} {r : Nat → Nat} {p : Program n} {s : State n}

def check (r : Nat → Nat) (p : Program n) : Bool :=
  (List.finRange n).all fun i => verify r [] [] [] (p i)

def StackValid (r : Nat → Nat) (sent : List Nat) : List Frame → Prop
  | [] => True
  | f :: fs => verify r (suspended fs) f.held sent f.resume = true ∧ StackValid r sent fs

def Valid (r : Nat → Nat) (t : Thread) : Prop :=
  verify r (suspended t.stack) t.held t.sent t.code = true ∧ StackValid r t.sent t.stack

private theorem monotone (code : Code) {outer held before after : List Nat}
    (more : ∀ x ∈ before, x ∈ after)
    (ok : verify r outer held before code = true) :
    verify r outer held after code = true := by
  induction code generalizing outer held before after <;>
    simp only [verify, Bool.and_eq_true, List.contains_iff_mem] at ok ⊢
  case ret => exact ok
  case acquire ih => exact ⟨ok.1, ih more ok.2⟩
  case release ih => exact ⟨ok.1, ih more ok.2⟩
  case publish x k ih =>
    apply ih _ ok
    intro y mem
    simp at mem ⊢
    exact mem.imp_right (more y)
  case wait x k ih => exact ⟨more x ok.1, ih more ok.2⟩
  case attempt a b => exact ⟨⟨ok.1.1, a more ok.1.2⟩, b more ok.2⟩
  case callback a b => exact ⟨a more ok.1, b more ok.2⟩
  case irq a b => exact ⟨⟨ok.1.1, a more ok.1.2⟩, b more ok.2⟩

private theorem stack_publish {sent : List Nat} {fs : List Frame} (x : Nat)
    (ok : StackValid r sent fs) : StackValid r (x :: sent) fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    exact ⟨monotone _ (fun _ mem => .tail _ mem) ok.1, ih ok.2⟩

theorem local_preservation {t u : Thread} {available signalled : Nat → Bool} {d : Bool}
    (ok : Valid r t) (run : step t available signalled d = some u) : Valid r u := by
  rcases t with ⟨held, sent, code, stack⟩
  obtain ⟨head, rest⟩ := ok
  cases code <;> simp only [step, verify, Bool.and_eq_true] at head run
  case ret =>
    cases stack with
    | nil => contradiction
    | cons f fs =>
      simp only [head, ite_true] at run
      cases run
      exact rest
  case acquire =>
    split at run <;> cases run
    exact ⟨head.2, rest⟩
  case release =>
    split at run <;> cases run
    exact ⟨head.2, rest⟩
  case wait =>
    split at run <;> cases run
    exact ⟨head.2, rest⟩
  case publish x _ =>
    cases run
    exact ⟨head, stack_publish x rest⟩
  case attempt =>
    split at run <;> cases run
    · exact ⟨head.1.2, rest⟩
    · exact ⟨head.2, rest⟩
  case callback =>
    cases run
    exact ⟨head.1, head.2, rest⟩
  case irq =>
    split at run <;> cases run
    · exact ⟨head.1.2, head.2, rest⟩
    · exact ⟨head.2, rest⟩

theorem preservation (ok : check r p = true) (path : Reaches p s) :
    ∀ i, Valid r (s i) := by
  induction path with
  | start => exact fun i => ⟨List.all_eq_true.mp ok i (by simp), trivial⟩
  | @step before i t d _ run ih =>
    intro j
    by_cases same : j = i
    · subst j
      simpa [update] using local_preservation (ih i) run
    · simpa [update, same] using ih j

-- A checked attempt cannot already own the same resource, including in
-- an older frame. Failure always preserves every pre-existing hold.
theorem try_ownership {i : Fin n} {x : Nat} {yes no : Code} {u : Thread} {d : Bool}
    (ok : check r p = true) (path : Reaches p s)
    (atTry : (s i).code = .attempt x yes no) (run : next? s i d = some u) :
    (x ∈ owned u ↔ free s x = true) ∧
    (free s x = true → u = { s i with held := x :: (s i).held, code := yes }) ∧
    (free s x = false → u = { s i with code := no }) := by
  have valid := (preservation ok path i).1
  rw [atTry] at valid
  simp [verify] at valid
  cases avail : free s x <;> simp [next?, step, atTry, avail] at run <;> subst u <;>
    simp [owned] <;> grind

-- The wait relation includes all suspended owners. A group is closed
-- only if each unavailable lock is held by some member of the group.
def Blocked (s : State n) (g : Fin n → Prop) (i : Fin n) : Prop :=
  finished (s i) = false ∧ (∃ d, next? s i d = none) ∧
    match (s i).code with
    | .acquire x _ => ∃ j, g j ∧ x ∈ owned (s j)
    | _ => True

def InternalDeadlock (s : State n) : Prop :=
  ∃ g : Fin n → Prop, (∃ i, g i) ∧ ∀ i, g i → Blocked s g i

private theorem blocked_acquisition {g : Fin n → Prop} {i : Fin n}
    (valid : Valid r (s i)) (stuck : Blocked s g i) :
    ∃ x j, g j ∧ x ∈ owned (s j) ∧ ∀ y ∈ owned (s i), r x < r y := by
  obtain ⟨unfinished, ⟨d, stopped⟩, within⟩ := stuck
  have head := valid.1
  cases op : (s i).code <;>
    simp [finished, op, verify, next?, step] at head unfinished stopped within
  case ret =>
    cases frames : (s i).stack with
    | nil => simp [frames, head] at unfinished
    | cons => simp [frames, head] at stopped
  case acquire =>
    obtain ⟨j, member, owns⟩ := within
    exact ⟨_, j, member, owns, fun y h => (List.mem_append.mp h).elim (head.1.1 y) (head.1.2 y)⟩
  case release => exact False.elim (stopped head.1)
  case wait x _ =>
    have sent : ready s x = true := List.any_eq_true.mpr ⟨i, by simp, List.contains_iff_mem.mpr head.1⟩
    rw [sent] at stopped
    contradiction
  case irq => split at stopped <;> contradiction
  case attempt => split at stopped <;> contradiction

theorem deadlock_free (ok : check r p = true) (path : Reaches p s) :
    ¬ InternalDeadlock s := by
  rintro ⟨group, ⟨first, member⟩, closed⟩
  have waits := fun i h => blocked_acquisition (preservation ok path i) (closed i h)
  have exclude : ∀ bound i, group i → ∀ x ∈ owned (s i), r x < bound → False := by
    intro bound
    induction bound with
    | zero => exact fun _ _ _ _ lt => Nat.not_lt_zero _ lt
    | succ bound ih =>
      intro i inside x holds lt
      obtain ⟨y, j, stuck, busy, smaller⟩ := waits i inside
      exact ih j stuck y busy (Nat.lt_of_lt_of_le (smaller x holds) (Nat.le_of_lt_succ lt))
  obtain ⟨x, j, stuck, busy, _⟩ := waits first member
  exact exclude _ j stuck x busy (Nat.lt_succ_self _)

theorem progress (d : Bool) (ok : check r p = true) (path : Reaches p s)
    (pending : ∃ i, finished (s i) = false) : ∃ i t, next? s i d = some t := by
  apply Classical.byContradiction
  intro none
  apply deadlock_free ok path
  refine ⟨fun i => finished (s i) = false, pending, ?_⟩
  intro i unfinished
  have stopped : next? s i d = Option.none := by
    cases run : next? s i d with
    | none => rfl
    | some t => exact False.elim (none ⟨i, t, run⟩)
  refine ⟨unfinished, ⟨d, stopped⟩, ?_⟩
  cases op : (s i).code <;> try trivial
  case acquire =>
    simp [next?, step, op, free] at stopped
    obtain ⟨j, owns⟩ := stopped
    refine ⟨j, ?_, owns⟩
    cases code : (s j).code <;> simp [finished, code]
    intro empty stack
    simp [owned, empty, stack, suspended] at owns

-- Depth zero is active. A suspended frame at depth k+1 waits for the
-- activation at depth k. A lock can belong to any depth, even when the
-- owner cannot resume until a handler on the same worker returns.
def holdsAt (t : Thread) (x : Nat) : Nat → Prop
  | 0 => x ∈ t.held
  | k + 1 => ∃ f, t.stack[k]? = some f ∧ x ∈ f.held

def FrameBlocked (s : State n) (g : Fin n → Nat → Prop) (i : Fin n) : Nat → Prop
  | 0 => finished (s i) = false ∧ (∃ d, next? s i d = none) ∧
      match (s i).code with
      | .acquire x _ => ∃ j depth, g j depth ∧ holdsAt (s j) x depth
      | _ => True
  | k + 1 => k < (s i).stack.length ∧ g i k

theorem no_blocked_frames (ok : check r p = true) (path : Reaches p s)
    (group : Fin n → Nat → Prop)
    (closed : ∀ i k, group i k → FrameBlocked s group i k) :
    ∀ i k, ¬ group i k := by
  have top (i : Fin n) (k : Nat) : group i k → group i 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun member => ih (closed i (k+1) member).2
  intro i k member
  apply deadlock_free ok path
  refine ⟨fun j => group j 0, ⟨i, top i k member⟩, ?_⟩
  intro j inside
  have blocked := closed j 0 inside
  rw [FrameBlocked] at blocked
  obtain ⟨pending, stopped, waits⟩ := blocked
  refine ⟨pending, stopped, ?_⟩
  cases op : (s j).code <;> try trivial
  rw [op] at waits
  obtain ⟨owner, depth, belongs, held⟩ := waits
  refine ⟨owner, top owner depth belongs, ?_⟩
  cases depth with
  | zero => exact List.mem_append_left _ held
  | succ depth =>
    obtain ⟨f, here, owns⟩ := held
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, List.mem_of_getElem? here, owns⟩)

#print axioms preservation
#print axioms try_ownership
#print axioms deadlock_free
#print axioms progress
#print axioms no_blocked_frames
end Omega.Synchronization.Psi.Nested
