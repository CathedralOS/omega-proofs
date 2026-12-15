import PsiProviderIdentity
import PsiNativeInput

namespace Omega.Synchronization.Compiler.Mandatory
open Hosted Hosted.Link Serial
open NativeInput (Input)

-- A sealed operation requires a decision even when a boundary call's
-- wire tag is identical to that of a normal service.
inductive Boundary where
  | ordinary | reentrant | activation | interrupt | callerOwned
  deriving DecidableEq

abbrev Declarations := Nat → Option Boundary

def permitted (decls : Declarations) (row : Input) : Bool :=
  NativeInput.reviewed row && match row with
    | .call id => decide (decls id = some .ordinary ∨ decls id = some .callerOwned)
    | .exit id => decide (decls id = some .ordinary)
    | _ => true

-- The first refusal sticks even across dormant bodies. Neither a caller
-- mode nor a serialized producer verdict is an input.
def screen (decls : Declarations) (rows : List Input) : Bool :=
  (rows.find? (fun r => !permitted decls r)).isNone

theorem screen_iff {decls rows} :
    screen decls rows = true ↔ ∀ r ∈ rows, permitted decls r = true := by
  simp [screen, List.find?_eq_none]

theorem refines {decls rows} (ok : screen decls rows = true) :
    NativeInput.first none rows = none := by
  exact (NativeInput.passes _ _).mpr ⟨rfl, fun r mem =>
    (Bool.and_eq_true _ _ |>.mp (screen_iff.mp ok r mem)).1⟩

theorem no_escape {decls rows t} (bad : t ≠ 0) (row : Input.other t ∈ rows) :
    screen decls rows = false := by
  exact Bool.eq_false_iff.mpr fun ok => NativeInput.refusal row bad (refines ok)

theorem no_reentry {decls : Declarations} {rows id}
    (bad : decls id ≠ some .ordinary) (unproved : decls id ≠ some .callerOwned)
    (row : Input.call id ∈ rows ∨ Input.exit id ∈ rows) : screen decls rows = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases row with h | h <;> have p := screen_iff.mp ok _ h <;> simp [permitted, bad, unproved] at p

-- Publication can retain hardware rows for target validation. This
-- never authorizes their execution in the portable interpreter.
def hardware : Input → Bool
  | .other tag => tag == 141 || tag == 142
  | _ => false

def publish (decls : Declarations) (rows : List Input) : Bool :=
  rows.all fun row => hardware row || permitted decls row

theorem publish_safe {decls rows} (ok : publish decls rows = true)
    {row} (mem : row ∈ rows) (ordinary : hardware row = false) :
    permitted decls row = true := by
  have h := List.all_eq_true.mp ok row mem
  simpa [ordinary] using h

theorem no_hardware {decls rows} (ok : screen decls rows = true)
    {row} (mem : row ∈ rows) : hardware row = false := by
  cases row with
  | other tag =>
    by_cases z : tag = 0
    · subst tag; decide
    · exact False.elim (Bool.eq_false_iff.mp (no_escape z mem) ok)
  | _ => rfl

#print axioms publish_safe
#print axioms no_hardware

-- The self-host interpreter only executes a complete, nonempty scan
-- with no boundary slots and no effects. The counters are recomputed
-- from the loaded image. Incomplete scans (including overflow) refuse.
def selfHost (complete slots : Bool) (xs : List Nat) : Bool :=
  complete && !slots && decide ((Compatibility.summarize xs).rows > 0) &&
    decide ((Compatibility.summarize xs).obligations = 0)

theorem neutral_iff {complete slots xs} :
    selfHost complete slots xs = true ↔
    complete = true ∧ slots = false ∧
      Compatibility.check (Compatibility.summarize xs) xs = true := by
  simp [selfHost, Compatibility.absence_iff, Compatibility.summarize, and_assoc,
    List.filter_eq_nil_iff, List.length_pos_iff]

theorem no_blocked_group {complete slots xs} (ok : selfHost complete slots xs = true)
    (blocked : Nat → Prop) : ¬ Compatibility.BlockWitness xs blocked :=
  Compatibility.no_witness (neutral_iff.mp ok).2.2 blocked

-- Runtime installation is after source publication and can independently
-- reject a previously published or externally supplied image. Missing
-- capture cannot create an invocation. There is no unreported constructor.
private def installChecked (q : Request) (bs : List Body) (offers : Offers) (catalog : List Nat)
    (table : Bindings) (capture : Option Installation) (live : Nat → Bool) :
    Option Installation :=
  match capture with
  | none => none
  | some p =>
    if q.bytes = p.bytes ∧ q.entry = p.entry ∧ check reviewed p live ∧
       catalog = p.descriptors ∧ supported offers table ∧ linked bs table p
    then some p else none

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {table : Bindings} {capture : Option Installation} {p : Installation} {live : Nat → Bool}

private theorem installChecked_iff :
    installChecked q bs offers catalog table capture live = some p ↔
      capture = some p ∧ Gate.replay q bs offers catalog table p live = true := by
  cases capture with
  | none => simp [installChecked]
  | some actual =>
    simp only [installChecked, Gate.replay, certified, admit, install, prepare, Bool.and_eq_true,
      decide_eq_true_eq]
    repeat' split
    all_goals simp_all <;> grind

def launch (req : Request) (bodies : List Body) (supplies : Offers) (descs : List Nat)
    (links : Bindings) (actual : Option Installation) (active : Nat → Bool) :
    Option Installation :=
  if req.bytes.size = 0 then none
  else installChecked req bodies supplies descs links actual active

theorem launch_iff :
    launch q bs offers catalog table capture live = some p ↔
      capture = some p ∧ q.bytes.size ≠ 0 ∧ Gate.replay q bs offers catalog table p live = true := by
  by_cases absent : q.bytes.size = 0 <;> simp [launch, absent, installChecked_iff]

theorem deadlock_free (ok : launch q bs offers catalog table capture live = some p)
    (env : Environment) :
    capture = some p ∧ q.bytes.size ≠ 0 ∧ q.bytes = p.bytes ∧ q.entry = p.entry ∧ catalog = p.descriptors ∧
    p.bodies = bs.map (bind table) ∧
    (∀ alt proposed, Gate.replay q bs offers catalog alt p proposed = true →
      ∀ k, table.lookup k = alt.lookup k) ∧
    Execution reviewed q p live env [p.entry] .running ∧
    ∀ stack s, Execution reviewed q p live env stack s → s ≠ .internal ∧ s ≠ .reentered := by
  obtain ⟨same, nonempty, replay⟩ := launch_iff.mp ok
  obtain ⟨bytes, entry, order, exactBodies, safe⟩ := Gate.replay_safe replay env
  exact ⟨same, nonempty, bytes, entry, order, exactBodies, fun _ _ other => replay_unique replay other, safe⟩

#print axioms screen_iff
#print axioms refines
#print axioms no_escape
#print axioms no_reentry
#print axioms neutral_iff
#print axioms no_blocked_group
#print axioms launch_iff
#print axioms deadlock_free
end Omega.Synchronization.Compiler.Mandatory
