import PsiNested

namespace Omega.Synchronization.Psi.Nested.Ownership

variable {n : Nat} {p : Program n} {s : State n}
variable {t u : Thread} {available signalled : Nat → Bool} {deliver : Bool}

-- A callback or delivered interrupt suspends the entire current activation.
-- Publications remain visible, but the child starts with no local holds.
theorem entry_exact (kind : Kind) (body resume : Code)
    (trigger : match kind with
      | .callback id => t.code = .callback id body resume
      | .irq x => t.code = .irq x body resume ∧ deliver = true) :
    let child := enter t kind body resume
    step t available signalled deliver = some child ∧
    child = ⟨[], t.sent, body, ⟨kind, t.held, resume⟩ :: t.stack⟩ ∧
    suspended child.stack = owned t ∧ owned child = owned t := by
  refine ⟨?_, rfl, rfl, rfl⟩
  cases kind with
  | callback id => simp [step, show t.code = .callback id body resume from trigger]
  | irq x =>
    obtain ⟨code, delivered⟩ := trigger
    simp [step, code, delivered]

-- A nested return pops exactly one frame and cannot abandon any local
-- locks. It restores the caller's stack, holds and continuation, retaining
-- every publication made during the child activation.
theorem return_exact {f : Frame} {fs : List Frame}
    (code : t.code = .ret) (stack : t.stack = f :: fs) :
    step t available signalled deliver = some u ↔
      t.held = [] ∧ u = ⟨f.held, t.sent, f.resume, fs⟩ ∧ owned u = owned t := by
  simp [step, code, stack]
  intro clear
  constructor
  · rintro rfl
    simp [owned, suspended, clear, stack]
  · exact fun restored => restored.1.symm

-- Flattening exposes duplicates within the active frame, within any
-- suspended frame, and across distinct frames of the same worker.
def Exclusive (s : State n) : Prop :=
  (∀ i, (owned (s i)).Nodup) ∧
  ∀ i j x, x ∈ owned (s i) → x ∈ owned (s j) → i = j

-- In a single advance an ownership list can only shrink, stay unchanged
-- or gain one previously available lock.
private theorem change (run : step t available signalled deliver = some u) :
    (owned u).Sublist (owned t) ∨
      ∃ x, available x = true ∧ owned u = x :: owned t := by
  rcases t with ⟨held, sent, code, stack⟩
  cases code <;> simp only [step] at run
  case ret =>
    cases stack with
    | nil => contradiction
    | cons f fs =>
      dsimp only at run
      split at run <;> cases run
      rename_i clear
      simp [owned, suspended, List.isEmpty_iff.mp clear]
  case acquire x _ =>
    split at run <;> cases run
    exact .inr ⟨x, by assumption, rfl⟩
  case attempt x _ _ =>
    split at run <;> cases run
    · exact .inr ⟨x, by assumption, rfl⟩
    · exact .inl (.refl _)
  case release =>
    split at run <;> cases run
    exact .inl (List.erase_sublist.append_right _)
  all_goals
    (try split at run)
    all_goals cases run
    all_goals exact .inl (.refl _)

private theorem preserve {i : Fin n} (before : Exclusive s)
    (run : next? s i deliver = some t) : Exclusive (update s i t) := by
  have active : (owned t).Nodup ∧
      ∀ j x, x ∈ owned t → x ∈ owned (s j) → i = j := by
    rcases change run with shrink | ⟨x, fresh, added⟩
    · exact ⟨shrink.nodup (before.1 i),
             fun j y holds other => before.2 i j y (shrink.subset holds) other⟩
    · simp [free] at fresh
      rw [added]
      refine ⟨List.nodup_cons.mpr ⟨fresh i, before.1 i⟩, ?_⟩
      intro j y holds other
      rcases List.mem_cons.mp holds with rfl | prior
      · exact False.elim (fresh j other)
      · exact before.2 i j y prior other
  constructor
  · intro j
    unfold update
    split
    · exact active.1
    · exact before.1 j
  · intro a b x
    by_cases left : a = i <;> by_cases right : b = i <;>
      simp only [update, left, right, ↓reduceIte]
    · exact fun _ _ => True.intro
    · exact active.2 b x
    · exact fun holds other => left (active.2 a x other holds).symm
    · exact before.2 a b x

-- This invariant needs neither admission nor a rank certificate.
theorem exclusive (path : Reaches p s) : Exclusive s := by
  induction path with
  | start => simp [Exclusive, initial, owned, suspended]
  | step _ run ih => exact preserve ih run

-- A child cannot use release to unlock any of its suspended callers.
theorem no_unlock (path : Reaches p s) (i : Fin n) {x : Nat} {k : Code}
    (saved : x ∈ suspended (s i).stack) (code : (s i).code = .release x k) :
    next? s i deliver = none := by
  have disjoint := (List.nodup_append.mp ((exclusive path).1 i)).2.2
  have absent : x ∉ (s i).held := fun holds => disjoint x holds x saved rfl
  simp [next?, step, code, absent]

#print axioms entry_exact
#print axioms return_exact
#print axioms exclusive
#print axioms no_unlock
end Omega.Synchronization.Psi.Nested.Ownership
