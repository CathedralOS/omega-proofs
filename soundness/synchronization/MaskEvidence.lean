import Interrupt

namespace Omega.Synchronization.MaskEvidence
open Interrupt

-- A local diagnostic can distinguish these two sets. At publication an
-- unsupported annotation cannot erase an exposure, even across machines.
structure Exposures where
  observed : Mask
  claimed : Mask

def possible (s : Exposures) : Mask := s.observed ||| s.claimed

def acquire (s : Exposures) (masked : Nat) (bit : Mask) : Exposures :=
  if masked == 0 then {s with observed := s.observed ||| bit}
  else {s with claimed := s.claimed ||| bit}

theorem conservative (s : Exposures) (masked : Nat) (bit : Mask) :
    possible (acquire s masked bit) = expose (possible s) bit := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  unfold acquire
  split <;> simp only [possible, expose, BitVec.getLsbD_or] <;> grind

abbrev Acquisition := Nat × Mask

def scan (s : Exposures) (events : List Acquisition) :=
  events.foldl (fun prev e => acquire prev e.1 e.2) s

def summary (handler : Mask) (s : Exposures) : Summary := ⟨handler, possible s⟩

theorem covers_trace (handler : Mask) (s : Exposures) (events : List Acquisition) :
    summary handler (scan s events) =
      (events.map fun e => Observation.unmasked e.2).foldl record (summary handler s) := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    change summary handler (scan (acquire s e.1 e.2) rest) = _
    rw [ih]
    simp [summary, record, conservative]

theorem no_mask_assumption {handler s events}
    (ok : disjoint (summary handler (scan s events)) = true)
    {masked bit} (member : (masked, bit) ∈ events) : handler &&& bit = 0 := by
  have seen : Has (.unmasked bit) (summary handler (scan s events)) := by
    rw [covers_trace]
    exact collected (List.mem_map.mpr ⟨(masked, bit), member, rfl⟩)
  exact no_conflict ok (by simp [Has, summary]) seen

-- A restore can unmask. It cannot by itself prove that interrupts ran
-- enabled. Model an arbitrary initial state and a stack of saved masks.
structure State where
  enabled : Bool
  saved : List Bool
structure Instruction where
  erased : Bool
  op : Nat
  arg : Nat

def mayUnmask (op arg : Nat) : Bool :=
  (op == 141 && arg == 12) || (op == 147 && arg == 1)

def nextEnable (saw erased : Bool) (op arg : Nat) : Bool :=
  if erased then saw
  else if op == 141 && arg == 12 then true
  else if op == 147 || (op == 141 && arg == 11) then false
  else saw

inductive Step : State → Instruction → State → Prop where
  | erased (s op arg) : Step s ⟨true, op, arg⟩ s
  | enable (s) : Step s ⟨false, 141, 12⟩ {s with enabled := true}
  | disable (s) : Step s ⟨false, 141, 11⟩ {s with enabled := false}
  | save (s) : Step s ⟨false, 147, 0⟩ ⟨false, s.enabled :: s.saved⟩
  | restore (current prior rest) :
      Step ⟨current, prior :: rest⟩ ⟨false, 147, 1⟩ ⟨prior, rest⟩
  | ordinary (s op arg) (other : op ≠ 147) (asm : op = 141 → arg ≠ 12 ∧ arg ≠ 11) :
      Step s ⟨false, op, arg⟩ s

theorem exposure_detected {s i t} (ran : Step s i t)
    (masked : s.enabled = false) (enabled : t.enabled = true) :
    i.erased = false ∧ mayUnmask i.op i.arg = true := by
  cases ran <;> simp [mayUnmask] at * <;> grind

inductive Runs : State → List Instruction → State → Prop where
  | nil (s) : Runs s [] s
  | cons {s i t rest last} (first : Step s i t) (tail : Runs t rest last) :
      Runs s (i :: rest) last

def transfer (saw : Bool) (inst : Instruction) := nextEnable saw inst.erased inst.op inst.arg

theorem must_enabled {s code t} (ran : Runs s code t)
    (accepted : code.foldl transfer false = true) : t.enabled = true := by
  suffices ∀ initial, (initial = true → s.enabled = true) →
      code.foldl transfer initial = true → t.enabled = true from
    this false (by simp) accepted
  clear accepted
  induction ran with
  | nil => exact fun _ prior saw => prior saw
  | cons first _ ih =>
    intro initial prior seen
    refine ih (transfer initial _) ?_ seen
    cases first <;> simp [transfer, nextEnable] at * <;> grind

example : disjoint (summary 2 (scan ⟨0, 0⟩ [(1, 2)])) = false := by decide
example : disjoint (summary 2 (scan ⟨0, 0⟩ [(1, 4)])) = true := by decide
example : Runs ⟨false, []⟩ [⟨false, 147, 0⟩, ⟨false, 147, 1⟩] ⟨false, []⟩ :=
  .cons (.save _) (.cons (.restore _ _ _) (.nil _))

-- Rust keeps one three-way mask fact per CFG point. An unknown fact
-- includes both hardware states and is the initial fact for open entries.
inductive Fact where
  | masked
  | unmasked
  | unknown
  deriving DecidableEq

-- At block entry we can credit a guaranteed incoming window. A
-- function's own enable effect always starts unproved.
def initial (mask : Fact) := (decide (mask = .unmasked), false)

def join (a b : Fact) : Fact := if a = b then a else .unknown

def onReturn (masked unmasked : Bool) : Fact :=
  match masked, unmasked with
  | true, false => .masked
  | false, true => .unmasked
  | _, _ => .unknown

def covers (fact : Fact) (enabled : Bool) : Prop :=
  fact = .unknown ∨ (fact = .unmasked ∧ enabled = true) ∨ (fact = .masked ∧ enabled = false)

theorem initial_sound {s enabled} (valid : covers s enabled) :
    ((initial s).1 = true → enabled = true) ∧ (initial s).2 = false := by
  cases s <;> simp [initial, covers] at * <;> exact valid

theorem join_covers {a b enabled} (possible : covers a enabled ∨ covers b enabled) :
    covers (join a b) enabled := by
  cases a <;> cases b <;> simp [covers, join] at possible ⊢ <;> exact possible

theorem return_covers {off on enabled : Bool}
    (disabled : off = true → enabled = false) (active : on = true → enabled = true) :
    covers (onReturn off on) enabled := by
  cases off <;> cases on <;> simp [covers, onReturn] at * <;> assumption

-- For each edge, a return has to satisfy the two exit implications. A
-- transient enable inside the callee is insufficient evidence for either.
inductive Effect where
  | keep
  | enable
  | disable
  | unknown
  | call (off on : Bool)

def transferFact (prior : Fact) : Effect → Fact
  | .keep => prior
  | .enable => .unmasked
  | .disable => .masked
  | .unknown => .unknown
  | .call off on => onReturn off on

inductive Moves (enabled : Bool) : Effect → Bool → Prop where
  | keep : Moves enabled .keep enabled
  | enable : Moves enabled .enable true
  | disable : Moves enabled .disable false
  | unknown (next) : Moves enabled .unknown next
  | call {off on next} (disabled : off = true → next = false)
      (active : on = true → next = true) : Moves enabled (.call off on) next

structure Graph where
  entry : Nat
  edges : Nat → List (Effect × Nat)

inductive Reach (g : Graph) : Nat → Bool → Prop where
  | entry (enabled) : Reach g g.entry enabled
  | step {src dst before after effect} (prior : Reach g src before)
      (edge : (effect, dst) ∈ g.edges src) (ran : Moves before effect after) :
      Reach g dst after

theorem path_sound {g : Graph} {table : Nat → Fact}
    (start : table g.entry = .unknown)
    (stable : ∀ src effect dst, (effect, dst) ∈ g.edges src →
      join (table dst) (transferFact (table src) effect) = table dst)
    {point enabled} (path : Reach g point enabled) : covers (table point) enabled := by
  induction path with
  | entry => exact .inl start
  | @step src dst before after effect _ edge ran ih =>
    have afterStep : covers (transferFact (table src) effect) after := by
      cases ran with
      | keep => exact ih
      | call off on => exact return_covers off on
      | _ => simp [transferFact, covers]
    exact stable src effect dst edge ▸ join_covers (a := table dst) (.inr afterStep)

example : join .masked .unmasked = .unknown := by decide
example : onReturn false false = .unknown := by decide
example : onReturn true true = .unknown := by decide

end Omega.Synchronization.MaskEvidence

#print axioms Omega.Synchronization.MaskEvidence.conservative
#print axioms Omega.Synchronization.MaskEvidence.covers_trace
#print axioms Omega.Synchronization.MaskEvidence.no_mask_assumption
#print axioms Omega.Synchronization.MaskEvidence.exposure_detected
#print axioms Omega.Synchronization.MaskEvidence.must_enabled
#print axioms Omega.Synchronization.MaskEvidence.join_covers
#print axioms Omega.Synchronization.MaskEvidence.return_covers
#print axioms Omega.Synchronization.MaskEvidence.path_sound
#print axioms Omega.Synchronization.MaskEvidence.initial_sound
