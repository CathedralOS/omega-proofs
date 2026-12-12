import WorkerKernels

namespace Omega.Synchronization.Refinement

-- A slice is a set of participants whose lack of progress suffices to
-- keep this participant blocked. A wait with alternative producers must
-- account for all alternatives. One unavailable prerequisite can suffice
-- when progress requires all of them. An empty slice covers stranded exits.
structure System where
  State : Type
  Participant : Type
  initial : State
  step : State → State → Prop
  blocked : State → (Participant → Prop) → Participant → Prop

inductive Path (s : System) (start : s.State) : s.State → Prop where
  | refl : Path s start start
  | next {mid last} (before : Path s start mid) (step : s.step mid last) : Path s start last

def Free (s : System) : Prop :=
  ∀ last, Path s s.initial last → ∀ group : s.Participant → Prop,
    (∀ w, group w → s.blocked last group w) → ∀ w, ¬ group w

def image {X Y : Type} (f : X → Y) (group : X → Prop) : Y → Prop :=
  fun y => ∃ x, group x ∧ f x = y

-- Each implementation transition can correspond to zero or many model
-- transitions. The same identity mapping must work for all participants
-- and all candidate blocker sets at a related pair of states.
structure Simulation (impl model : System) where
  relates : impl.State → model.State → Prop
  initial : relates impl.initial model.initial
  advances : ∀ {x y z}, relates x y → impl.step x z →
    ∃ t, Path model y t ∧ relates z t
  reflects : ∀ {x y}, relates x y → ∃ role : impl.Participant → model.Participant,
    ∀ group w, impl.blocked x group w → model.blocked y (image role group) (role w)

variable {a b c : System}

private theorem append {x y z : a.State} (p : Path a x y) (q : Path a y z) : Path a x z := by
  induction q with
  | refl => exact p
  | next _ step ih => exact .next ih step

theorem lift_path (pass : Simulation a b) {x y z} (pair : pass.relates x y)
    (path : Path a x z) : ∃ t, Path b y t ∧ pass.relates z t := by
  induction path with
  | refl => exact ⟨_, .refl, pair⟩
  | next _ step ih =>
    obtain ⟨_, prefixPath, mid⟩ := ih
    obtain ⟨_, tail, last⟩ := pass.advances mid step
    exact ⟨_, append prefixPath tail, last⟩

def compose (first : Simulation a b) (second : Simulation b c) : Simulation a c where
  relates x z := ∃ y, first.relates x y ∧ second.relates y z
  initial := ⟨_, first.initial, second.initial⟩
  advances := by
    rintro x z next ⟨_, left, right⟩ step
    obtain ⟨_, path, mid⟩ := first.advances left step
    obtain ⟨_, steps, last⟩ := lift_path second right path
    exact ⟨_, steps, _, mid, last⟩
  reflects := by
    rintro x z ⟨_, left, right⟩
    obtain ⟨f, mf⟩ := first.reflects left
    obtain ⟨g, mg⟩ := second.reflects right
    refine ⟨g ∘ f, ?_⟩
    intro group w blocked
    have same : image (g ∘ f) group = image g (image f group) := by
      funext q
      apply propext
      constructor
      · rintro ⟨i, member, rfl⟩
        exact ⟨_, ⟨i, member, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, member, rfl⟩, rfl⟩
        exact ⟨i, member, rfl⟩
    rw [same]
    exact mg _ _ (mf group w blocked)

theorem preserves (pass : Simulation a b) (checked : Free b) : Free a := by
  intro last path group stuck w member
  obtain ⟨target, steps, related⟩ := lift_path pass pass.initial path
  obtain ⟨role, reflect⟩ := pass.reflects related
  have closed : ∀ actor, image role group actor → b.blocked target (image role group) actor := by
    rintro _ ⟨i, here, rfl⟩
    exact reflect _ _ (stuck i here)
  exact checked _ steps _ closed (role w) ⟨w, member, rfl⟩

open Workers

def workers {n : Nat} (program : Fin n → Code) : System where
  State := State n
  Participant := Fin n
  initial := initial program
  step before after := ∃ active,
    Local before (before active) (after active) ∧
    ∀ worker, worker ≠ active → after worker = before worker
  blocked := Blocked

theorem compiled {n : Nat} {program : Fin n → Code} {allows : Nat → Nat → Bool}
    (pass : Simulation a (workers program))
    (accepted : checkEdges allows program = true) (ordered : NoChain allows) : Free a := by
  apply preserves pass
  intro last path group closed
  have reachable : Reaches program last := by
    clear closed
    induction path with
    | refl => exact .start
    | next _ step ih =>
      obtain ⟨active, runs, others⟩ := step
      exact .step ih active runs others
  exact from_kernel accepted ordered reachable group closed

-- The implementation and model have exactly the same paths. Only the
-- implementation strands a participant, so a step simulation alone would
-- allow this invalid transformation.
private def stopped (stuck : Prop) : System where
  State := Unit
  Participant := Unit
  initial := ()
  step _ _ := False
  blocked _ _ _ := stuck

example : ¬ Nonempty (Simulation (stopped True) (stopped False)) := by
  rintro ⟨pass⟩
  obtain ⟨_, reflect⟩ := pass.reflects pass.initial
  exact reflect (fun _ => True) () trivial

end Omega.Synchronization.Refinement

#print axioms Omega.Synchronization.Refinement.compose
#print axioms Omega.Synchronization.Refinement.lift_path
#print axioms Omega.Synchronization.Refinement.preserves
#print axioms Omega.Synchronization.Refinement.compiled
