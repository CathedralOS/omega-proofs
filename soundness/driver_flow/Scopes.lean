namespace Omega.DriverScope

abbrev Prefix {α : Type} (a b : List α) := ∃ t, b = a ++ t
theorem take_saved {a b : List α} (p : Prefix a b) : b.take a.length = a := by
  obtain ⟨suffix, rfl⟩ := p
  simp
inductive Mode | plain | guarded | saved deriving DecidableEq, Repr
inductive Slot (α : Type) | plain | guarded | saved (snapshot : List α)
-- These are the compiled Vec operations on one returning path.
inductive Write | append | clear deriving DecidableEq, Repr
inductive Writes {α} : List Write → List α → List α → Prop
  | done : Writes [] before before
  | append (binding : α) : Writes rest (before ++ [binding]) after → Writes (.append :: rest) before after
  | clear : Writes rest [] after → Writes (.clear :: rest) before after

theorem writes_extend {before after : List α} {edits : List Write}
    (run : Writes edits before after) (safe : edits.all (· == .append) = true) :
    ∃ suffix, after = before ++ suffix ∧ suffix.length = edits.length := by
  induction run with
  | done => exact ⟨[], by simp⟩
  | append binding _ ih =>
    obtain ⟨s, h, n⟩ := ih (by simpa using safe)
    exact ⟨binding :: s, by simpa [List.append_assoc] using h, by simp [n]⟩
  | clear => simp at safe

inductive Action | push (mode : Mode) | write (edits : List Write) deriving DecidableEq, Repr

def floor {α} : List (Slot α) → Option (List α)
  | [] => none
  | .saved p :: _ => some p
  | _ :: rest => floor rest

def Fits {α} (root ctx : List α) : List (Slot α) → Prop
  | [] => ctx = root
  | .saved p :: rest => Prefix p ctx ∧ Fits root p rest
  | .plain :: rest => Fits root ctx rest
  | .guarded :: rest => (floor rest).isSome = true ∧ Fits root ctx rest

theorem change_above {root before after low : List α} {stack : List (Slot α)}
    (h : Fits root before stack) (f : floor stack = some low) (p : Prefix low after) :
    Fits root after stack := by
  induction stack generalizing before after low with
  | nil => simp [floor] at f
  | cons a tail ih =>
    cases a with
    | plain => exact ih h f p
    | guarded => exact ⟨h.1, ih h.2 f p⟩
    | saved v =>
      simp [floor] at f
      subst low
      exact ⟨p, h.2⟩

theorem floor_prefix {root ctx low : List α} {stack : List (Slot α)}
    (fit : Fits root ctx stack) (f : floor stack = some low) : Prefix low ctx := by
  induction stack with
  | nil => simp [floor] at f
  | cons a tail ih =>
    cases a with
    | plain => exact ih fit f
    | guarded => exact ih fit.2 f
    | saved v => simp [floor] at f; exact f ▸ fit.1

def safe : Bool → List Action → Bool
  | _, [] => true
  | _, .push .saved :: t => safe true t
  | b, .push .plain :: t => safe b t
  | b, .push .guarded :: t => b && safe b t
  | b, .write edits :: t => (b && edits.all (· == .append)) && safe b t

-- The driver and callback both execute their actual vector operations.
inductive Effects {α} : List Action → List α → List (Slot α) → List α → List (Slot α) → Prop
  | done : Effects [] ctx stack ctx stack
  | plain : Effects t ctx (.plain :: stack) final last → Effects (.push .plain :: t) ctx stack final last
  | guarded : Effects t ctx (.guarded :: stack) final last → Effects (.push .guarded :: t) ctx stack final last
  | save : Effects t ctx (.saved ctx :: stack) final last → Effects (.push .saved :: t) ctx stack final last
  | write (executed : Writes edits before after) :
    Effects t after stack final last → Effects (.write edits :: t) before stack final last

theorem effects_fit {root ctx final : List α} {stack last : List (Slot α)} {as : List Action}
    (e : Effects as ctx stack final last) (ok : safe b as = true)
    (guard : b = true → (floor stack).isSome = true) (fit : Fits root ctx stack) :
    Fits root final last := by
  induction e generalizing b with
  | done => exact fit
  | plain _ ih => exact ih ok guard fit
  | guarded _ ih =>
    have hh := Bool.and_eq_true_iff.mp ok
    exact ih hh.2 guard ⟨guard hh.1, fit⟩
  | save _ ih => exact ih (b:=true) ok (by simp [floor]) ⟨⟨[], by simp⟩, fit⟩
  | @write edits before after _ stack _ _ executed _ ih =>
    have hh := Bool.and_eq_true_iff.mp ok
    obtain ⟨armed, safeWrites⟩ := Bool.and_eq_true_iff.mp hh.1
    obtain ⟨suffix, growth, _⟩ := writes_extend executed safeWrites
    have nonempty := guard armed
    cases f : floor stack with
    | none => simp [f] at nonempty
    | some low =>
      obtain ⟨tail, prior⟩ := floor_prefix fit f
      exact ih hh.2 guard (change_above fit f ⟨tail ++ suffix, by simp [growth, prior, List.append_assoc]⟩)

structure Rule where
  source : Option Mode -- none for dispatch
  transfer : Bool -- forward the popped saved prefix, preserving its position
  actions : List Action
  deriving DecidableEq, Repr

def Rule.valid (r : Rule) : Bool :=
  if r.transfer then r.source == some .saved && r.actions.isEmpty
  else safe (r.source == some .guarded) r.actions

-- A saved slot carries the binding vector as it was when Vec::len was read.
-- The concrete restore is Vec::truncate, modeled by taking the prefix.
inductive Step {α} (program : List Rule) :
    (List α × List (Slot α)) → (List α × List (Slot α)) → Prop
  | run (r : Rule) (hr : r ∈ program) (src : r.source = none) (ordinary : r.transfer = false)
        (e : Effects r.actions ctx stack final last) : Step program (ctx,stack) (final,last)
  | plain (r : Rule) (hr : r ∈ program) (src : r.source = some .plain) (ordinary : r.transfer = false)
        (e : Effects r.actions ctx stack final last) : Step program (ctx,.plain::stack) (final,last)
  | guarded (r : Rule) (hr : r ∈ program) (src : r.source = some .guarded) (ordinary : r.transfer = false)
        (e : Effects r.actions ctx stack final last) : Step program (ctx,.guarded::stack) (final,last)
  | restore (r : Rule) (hr : r ∈ program) (src : r.source = some .saved) (ordinary : r.transfer = false)
        (e : Effects r.actions (ctx.take snap.length) stack final last) :
        Step program (ctx,.saved snap::stack) (final,last)
  | transfer (r : Rule) (hr : r ∈ program) (src : r.source = some .saved) (passing : r.transfer = true) :
        Step program (ctx,.saved snap::stack) (ctx,.saved snap::stack)

theorem step_fits {program : List Rule} (checked : ∀ r ∈ program, r.valid = true)
    {s t : List α × List (Slot α)} (fit : Fits root s.1 s.2) (step : Step program s t) :
    Fits root t.1 t.2 := by
  cases step with
  | run r hr src ordinary e =>
    apply effects_fit (b:=false) e _ (by simp) fit
    simpa [Rule.valid, ordinary, src] using checked r hr
  | plain r hr src ordinary e =>
    apply effects_fit (b:=false) e _ (by simp) fit
    simpa [Rule.valid, ordinary, src, show (Mode.plain == Mode.guarded) = false from rfl] using checked r hr
  | guarded r hr src ordinary e =>
    apply effects_fit (b:=true) e _ (fun _ => fit.1) fit.2
    simpa [Rule.valid, ordinary, src] using checked r hr
  | restore r hr src ordinary e =>
    have restore := take_saved fit.1
    refine effects_fit (b:=false) e ?_ (by simp) ?_
    · simpa [Rule.valid, ordinary, src, show (Mode.saved == Mode.guarded) = false from rfl] using checked r hr
    · rw [restore]
      exact fit.2
  | transfer => exact fit

inductive Run {α} (program : List Rule) :
    (List α × List (Slot α)) → (List α × List (Slot α)) → Prop
  | start : Run program state state
  | next : Run program first here → Step program here last → Run program first last

theorem reached {program : List Rule} (checked : ∀ r ∈ program, r.valid = true)
    {state : List α × List (Slot α)} (run : Run program (initial,[]) state) :
    Fits initial state.1 state.2 := by
  induction run with
  | start => rfl
  | next _ step ih => exact step_fits checked ih step

theorem restored {program : List Rule} (checked : ∀ r ∈ program, r.valid = true)
    {initial final : List α} (run : Run program (initial,[]) (final,[])) : final = initial :=
  reached checked run

end Omega.DriverScope
