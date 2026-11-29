namespace Omega.DriverFlow

inductive Kind | inferred | checked | converted
  deriving DecidableEq, Repr

structure Frame where
  name : String
  input : Option Kind
  output : Kind
  deriving DecidableEq, Repr

def Frame.accepts (f : Frame) (k : Kind) : Bool :=
  match f.input with
  | none => k != .checked
  | some expected => k == expected

inductive Source | op (name : String) (kind : Kind) | frame (f : Frame)
  deriving DecidableEq, Repr

def Source.output : Source → Kind
  | .op _ k => k
  | .frame f => f.output

inductive Point | run (name : String) (kind : Kind) | delivered (kind : Kind)
  deriving DecidableEq, Repr

def Point.kind : Point → Kind
  | .run _ k | .delivered k => k

structure Rule where
  source : Source
  pushed : List Frame -- in physical push order
  next : Point
  deriving DecidableEq, Repr

def StackFits : Kind → List Frame → Kind → Bool
  | k, [], root => k == root
  | k, f :: fs, root => f.accepts k && StackFits f.output fs root

def Rule.balanced (r : Rule) : Bool :=
  StackFits r.next.kind r.pushed.reverse r.source.output

theorem fits_append {k middle root : Kind} {new saved : List Frame}
    (hn : StackFits k new middle = true) (hs : StackFits middle saved root = true) :
    StackFits k (new ++ saved) root = true := by
  induction new generalizing k with
  | nil =>
    simp [StackFits] at hn
    simpa [hn] using hs
  | cons f fs ih =>
    simp [StackFits] at hn ⊢
    exact ⟨hn.1, ih hn.2⟩

-- A raw resume uses the frame found by pop. Its preconditions contain no
-- requirement that the delivered kind is the kind the frame consumes.
inductive Step (program : List Rule) : (Point × List Frame) → (Point × List Frame) → Prop
  | dispatch (r : Rule) (hr : r ∈ program) (src : r.source = .op name k) :
    Step program (.run name k, stack) (r.next, r.pushed.reverse ++ stack)
  | resume (r : Rule) (hr : r ∈ program) (src : r.source = .frame f) :
    Step program (.delivered k, f :: stack) (r.next, r.pushed.reverse ++ stack)

inductive Run (program : List Rule) : (Point × List Frame) → (Point × List Frame) → Prop
  | start : Run program state state
  | next : Run program first here → Step program here last → Run program first last

theorem step_fits {program : List Rule} (checked : ∀ r ∈ program, r.balanced = true)
    {s t : Point × List Frame} {root : Kind}
    (fits : StackFits s.1.kind s.2 root = true) (step : Step program s t) :
    StackFits t.1.kind t.2 root = true := by
  cases step with
  | dispatch r hr src =>
    apply fits_append (middle := r.source.output) (checked r hr)
    simpa [src, Source.output, Point.kind] using fits
  | resume r hr src =>
    apply fits_append (middle := r.source.output) (checked r hr)
    simpa [src, Source.output] using (Bool.and_eq_true_iff.mp fits).2

theorem reached_fits {program : List Rule} (checked : ∀ r ∈ program, r.balanced = true)
    {s : Point × List Frame} (run : Run program (.run name root, []) s) :
    StackFits s.1.kind s.2 root = true := by
  induction run with
  | start => simp [StackFits, Point.kind]
  | next _ step ih => exact step_fits checked ih step

theorem returned_kind {program : List Rule} (checked : ∀ r ∈ program, r.balanced = true)
    (run : Run program (.run name root, []) (.delivered k, [])) : k = root := by
  simpa [StackFits, Point.kind] using reached_fits checked run

theorem receiver_kind {program : List Rule} (checked : ∀ r ∈ program, r.balanced = true)
    (run : Run program (.run name root, []) (.delivered k, f :: tail)) : f.accepts k = true :=
  (Bool.and_eq_true_iff.mp (reached_fits checked run)).1

end Omega.DriverFlow
