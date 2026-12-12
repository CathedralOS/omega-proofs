namespace Omega.Synchronization.Wake

abbrev Word := BitVec 64

inductive Test where
  | eq (value : Word)
  | ne (value : Word)
  | maskedEq (mask value : Word)
  | maskedNe (mask value : Word)
  | unknown

inductive Write where
  | store (value : Word)
  | fetchOr (bits : Word)
  | fetchAnd (bits : Word)
  | unknown

def holds (value : Word) : Test → Bool
  | .eq wanted => value == wanted
  | .ne forbidden => value != forbidden
  | .maskedEq mask wanted => (value &&& mask) == wanted
  | .maskedNe mask forbidden => (value &&& mask) != forbidden
  | .unknown => false

def guarantees : Write → Test → Bool
  | .store value, condition => holds value condition
  | .fetchOr bits, .eq wanted => bits == ~~~0 && wanted == ~~~0
  | .fetchOr bits, .ne forbidden => (bits &&& ~~~forbidden) != 0
  | .fetchOr bits, .maskedEq mask wanted => (bits &&& mask) == mask && wanted == mask
  | .fetchOr bits, .maskedNe mask forbidden => ((bits &&& mask) &&& ~~~forbidden) != 0
  | .fetchAnd bits, .eq wanted => bits == 0 && wanted == 0
  | .fetchAnd bits, .ne forbidden => (forbidden &&& ~~~bits) != 0
  | .fetchAnd bits, .maskedEq mask wanted => (bits &&& mask) == 0 && wanted == 0
  | .fetchAnd bits, .maskedNe mask forbidden => ((forbidden &&& mask) &&& ~~~bits) != 0
  | _, _ => false

-- Unknown writes have no constraint on their result.
def updates (prior next : Word) : Write → Prop
  | .store value => next = value
  | .fetchOr bits => next = prior ||| bits
  | .fetchAnd bits => next = prior &&& bits
  | .unknown => True

private theorem or_mask (prior bits mask : Word) (forced : bits &&& mask = mask) :
    (prior ||| bits) &&& mask = mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro index _
  have bit := congrArg (fun value : Word => value.getLsbD index) forced
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and] at bit ⊢
  grind

private theorem and_mask (prior bits mask : Word) (forced : bits &&& mask = 0) :
    (prior &&& bits) &&& mask = 0 := by
  rw [BitVec.and_assoc, forced]; simp

theorem guaranteed_wake {prior next : Word} {effect : Write} {condition : Test}
    (proven : guarantees effect condition = true) (ran : updates prior next effect) :
    holds next condition = true := by
  cases effect with
  | unknown => simp [guarantees] at proven
  | store value =>
    change next = value at ran
    subst next
    exact proven
  | fetchOr bits =>
    change next = prior ||| bits at ran
    subst next
    cases condition <;> simp only [guarantees, holds, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, Bool.false_eq_true] at proven ⊢
    case eq =>
      rw [proven.1, proven.2]
      apply BitVec.eq_of_getLsbD_eq
      intro index valid
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, decide_eq_true valid]
      simp
    case maskedEq => rw [proven.2]; exact or_mask _ _ _ proven.1
    all_goals
      intro equal
      apply proven
      rw [← equal]
      apply BitVec.eq_of_getLsbD_eq
      intro index valid
      simp [valid]
      <;> grind
  | fetchAnd bits =>
    change next = prior &&& bits at ran
    subst next
    cases condition <;> simp only [guarantees, holds, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, Bool.false_eq_true] at proven ⊢
    case eq => rw [proven.1, proven.2]; simp
    case maskedEq => rw [proven.2]; exact and_mask _ _ _ proven.1
    all_goals
      intro equal
      apply proven
      rw [← equal]
      apply BitVec.eq_of_getLsbD_eq
      intro index valid
      simp [valid]
      <;> grind

-- All live writes by a returning handler, in execution order. Writes
-- to other cells and erased operations cannot supply evidence.
structure Event where
  cell : Nat
  effect : Write
  erased : Bool

def observe (cell : Nat) (last : Write) (event : Event) : Write :=
  if !event.erased && event.cell == cell then event.effect else last

abbrev Memory := Nat → Word

inductive Runs : Memory → List Event → Memory → Prop
  | done (memory) : Runs memory [] memory
  | erased {before after event rest} (proofOnly : event.erased = true)
      (tail : Runs before rest after) : Runs before (event :: rest) after
  | write {before during after event rest} (live : event.erased = false)
      (effect : updates (before event.cell) (during event.cell) event.effect)
      (unchanged : ∀ cell, cell ≠ event.cell → during cell = before cell)
      (tail : Runs during rest after) : Runs before (event :: rest) after

private theorem last_effect {before after code} (path : Runs before code after)
    (cell : Nat) (previous : Write) (initial : ∃ prior, updates prior (before cell) previous) :
    ∃ prior, updates prior (after cell) (code.foldl (observe cell) previous) := by
  induction path generalizing previous with
  | done => exact initial
  | erased proofOnly _ ih => simpa [observe, proofOnly] using ih previous initial
  | @write before during after event rest live effect unchanged _ ih =>
    apply ih
    by_cases same : event.cell = cell
    · subst cell
      simpa [observe, live] using
        (show ∃ prior, updates prior (during event.cell) event.effect from ⟨_, effect⟩)
    · simpa [observe, live, same, unchanged cell (Ne.symm same)] using initial

theorem handler_wakes {before after code cell condition} (path : Runs before code after)
    (proven : guarantees (code.foldl (observe cell) .unknown) condition = true) :
    holds (after cell) condition = true := by
  obtain ⟨_, effect⟩ := last_effect path cell .unknown ⟨0, trivial⟩
  exact guaranteed_wake proven effect

end Omega.Synchronization.Wake

#print axioms Omega.Synchronization.Wake.guaranteed_wake
#print axioms Omega.Synchronization.Wake.handler_wakes
