import PsiHostedLink

namespace Omega.Synchronization.Compiler.Hosted.Gate
open Serial Link

-- Capture includes the receiver's selected entry. A missing projection
-- and an empty dispatch are distinct from a certificate for a pure image.
inductive Outcome where
  | refused | unreported | reported
  deriving DecidableEq

def fallback (strict forced : Bool) : Outcome :=
  if strict || forced then .refused else .unreported

def prepareHosted (strict forced captured : Bool) (q : Request) (bs : List Body)
    (offers : Offers) (catalog : List Nat) (table : Bindings) (p : Installation)
    (live : Nat → Bool) : Outcome :=
  if q.bytes ≠ p.bytes then .refused
  else if captured && check reviewed p live then
    if q.entry = p.entry ∧ catalog = p.descriptors ∧ supported offers table ∧ linked bs table p
    then .reported else .refused
  else fallback strict forced

variable {strict forced captured : Bool} {q : Request} {bs : List Body}
  {offers : Offers} {catalog : List Nat} {table : Bindings} {p : Installation}
  {live : Nat → Bool}

theorem reported_iff :
    prepareHosted strict forced captured q bs offers catalog table p live = .reported ↔
    captured = true ∧ catalog = p.descriptors ∧ certified q bs offers table p live = true := by
  simp only [prepareHosted, fallback, certified, admit, install, prepare, Bool.and_eq_true]
  repeat' split
  all_goals simp_all <;> grind

theorem unreported_iff :
    prepareHosted strict forced captured q bs offers catalog table p live = .unreported ↔
    q.bytes = p.bytes ∧ strict = false ∧ forced = false ∧
      (captured = false ∨ check reviewed p live = false) := by
  unfold prepareHosted fallback
  repeat' split
  all_goals simp_all <;> grind

theorem mandatory (required : strict || forced)
    (runs : prepareHosted strict forced captured q bs offers catalog table p live ≠ .refused) :
    prepareHosted strict forced captured q bs offers catalog table p live = .reported := by
  cases h : prepareHosted strict forced captured q bs offers catalog table p live with
  | refused => contradiction
  | reported => rfl
  | unreported =>
    obtain ⟨_, a, b, _⟩ := unreported_iff.mp h
    simp [a, b] at required

-- Exact catalog order, including duplicates, matters for indirect calls.
-- Both launch modes replay through this same predicate.
def replay (q : Request) (bs : List Body) (offers : Offers) (catalog : List Nat)
    (table : Bindings) (p : Installation) (live : Nat → Bool) : Bool :=
  decide (catalog = p.descriptors) && certified q bs offers table p live

theorem replay_iff :
    replay q bs offers catalog table p live = true ↔
      prepareHosted strict forced true q bs offers catalog table p live = .reported := by
  simp [replay, reported_iff]

theorem replay_safe (ok : replay q bs offers catalog table p live = true) (env : Environment) :
    q.bytes = p.bytes ∧ q.entry = p.entry ∧ catalog = p.descriptors ∧
    p.bodies = bs.map (bind table) ∧
    Execution reviewed q p live env [p.entry] .running ∧
    ∀ stack s, Execution reviewed q p live env stack s → s ≠ .internal ∧ s ≠ .reentered := by
  obtain ⟨same, admitted⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨bytes, entry, rest⟩ := certified_safe admitted env
  exact ⟨bytes, entry, of_decide_eq_true same, rest⟩

-- Neither the strict flag nor ordinary fallback can launder an unsupported
-- row, even when the offending body is outside the live set.
theorem no_report {b : Body} {r : Row} (body : b ∈ p.bodies) (row : r ∈ b.rows)
    (bad : decode r = .unknown) (ordinary : r ≠ (38,253)) :
    prepareHosted strict forced captured q bs offers catalog table p live ≠ .reported := by
  intro issued
  obtain ⟨_, _, cert⟩ := reported_iff.mp issued
  have admitted := (Bool.and_eq_true _ _ |>.mp cert).2
  have started := (safe admitted ⟨fun _ => False, by simp⟩).1
  have ok := (execution_admitted started).2.2
  have all := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).2).2
  have per := List.all_eq_true.mp all b body
  have allowed := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp per).1).2
  have known := (row_iff policy_reviewed r _).mp (List.all_eq_true.mp allowed r row)
  exact known.elim (fun ne => ne bad) (fun dormant => ordinary dormant.2)

#print axioms reported_iff
#print axioms unreported_iff
#print axioms mandatory
#print axioms replay_iff
#print axioms replay_safe
#print axioms no_report
end Omega.Synchronization.Compiler.Hosted.Gate
