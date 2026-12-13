import PsiSelfProjection

namespace Omega.Synchronization.Compiler.Publication

open SelfProjection

-- The cursor lists start at the last checked instruction and the last
-- appended operation. A prefix from an earlier machine is never an input.
inductive Argument where
  | direct (value : UInt64)
  | call (arguments : List UInt64)
  | pair (expected desired : UInt64)
  deriving DecidableEq

structure Row where
  tag : Nat
  dst : UInt64
  arg0 : UInt64
  operand : Argument
  payload : UInt64 × UInt64
  erased : Bool

def tracked (t : Nat) : Bool :=
  t == 13 || (71 ≤ t && t ≤ 76) || (121 ≤ t && t ≤ 126) || t == 147 || t == 148 ||
  (170 ≤ t && t ≤ 176)

structure Event where
  tag : Nat
  dst : UInt64
  arg0 : UInt64
  operand : Argument
  payload : UInt64 × UInt64
  deriving DecidableEq

def event (r : Row) : Event :=
  ⟨r.tag, r.dst, r.arg0, r.operand, r.payload⟩

def effects (rows : List Row) : List Event :=
  (rows.filter fun r => tracked r.tag).map event

def valid (r : Row) : Prop :=
  r.tag ≠ 255 ∧ (tracked r.tag = true → r.erased = false)

def compare : List Row → List Row → Bool
  | [], [] => true
  | x :: xs, [] => x.tag != 255 && !tracked x.tag && compare xs []
  | [], y :: ys => y.tag != 255 && !tracked y.tag && compare [] ys
  | x :: xs, y :: ys =>
    if x.tag = 255 ∨ y.tag = 255 then false
    else if !tracked x.tag then compare xs (y :: ys)
    else if !tracked y.tag then compare (x :: xs) ys
    else !x.erased && decide (event x = event y) && compare xs ys
termination_by xs ys => xs.length + ys.length

theorem compare_sound {xs ys : List Row} (ok : compare xs ys = true) :
    (∀ x ∈ xs, valid x) ∧ (∀ y ∈ ys, y.tag ≠ 255) ∧ effects xs = effects ys := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [compare] at ok
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at ok
      obtain ⟨_, tail, eq⟩ := ih ok.2
      simp [ok.1.1, effects, ok.1.2] at eq ⊢
      exact ⟨tail,eq⟩
  | cons x xs outer =>
    induction ys with
    | nil =>
      rw [compare] at ok
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at ok
      obtain ⟨tail, _, eq⟩ := outer ok.2
      have head : valid x := ⟨ok.1.1, by simp [ok.1.2]⟩
      simp [head, effects, ok.1.2] at eq ⊢
      exact ⟨tail,eq⟩
    | cons y ys inner =>
      rw [compare] at ok
      split at ok
      · contradiction
      next known =>
        obtain ⟨hx,hy⟩ := not_or.mp known
        split at ok
        next skip =>
          have notX : tracked x.tag = false := by simpa using skip
          obtain ⟨tail, all, eq⟩ := outer ok
          have head : valid x := ⟨hx, by simp [notX]⟩
          exact ⟨by simpa [head] using tail, all, by simpa [effects,notX] using eq⟩
        next active =>
          split at ok
          next skip =>
            have notY : tracked y.tag = false := by simpa using skip
            obtain ⟨all, tail, eq⟩ := inner ok
            exact ⟨all, by simpa [hy] using tail, by simpa [effects,notY] using eq⟩
          next both =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
            obtain ⟨left, right, eq⟩ := outer ok.2
            have head : valid x := ⟨hx, fun _ => ok.1.1⟩
            simp at active both
            exact ⟨by simpa [head] using left, by simpa [hy] using right, by
              simpa [effects,active,both,ok.1.2] using eq⟩

-- Link the cursor model to the two classifier vocabularies. Keep the
-- full 64-bit immediate until the operation chooses its selector.
structure Instruction where
  op : UInt8
  dst : UInt64
  arg0 : UInt64
  arg1 : UInt64
  -- Argument tables are the live prefix without the zero sentinel.
  arguments : List UInt64
  imm : UInt64
  erased : Bool

def fromCompiler (x : Instruction) : Input :=
  compilerInput x.op x.imm

def fromWire (x : Instruction) : Input :=
  .instruction x.op (selector x.op x.imm)

-- The comparison cursor distinguishes direct calls from other rows
-- sharing obligation 38. A bound call has no direct source counterpart.
def comparisonTag (classify : Input → Nat) (wire : Bool) (x : Instruction) : Nat :=
  if wire then
    match x.op with
    | 33 | 34 => 13
    | 35 => 255
    | _ => classify (fromWire x)
  else if x.op = 13 then 13 else classify (fromCompiler x)

-- The lists omit the zero sentinel. A zero-length slice reads nothing.
def readArgs (xs : List UInt64) (limit first : Nat) : Nat → Option (List UInt64)
  | 0 => some []
  | n+1 => do
    guard (0 < first ∧ first ≤ xs.length ∧ xs.length < limit)
    let value ← xs[first-1]?
    return value :: (← readArgs xs limit (first+1) n)

theorem read_exact {xs : List UInt64} {limit first n : Nat} {values}
    (ok : readArgs xs limit first n = some values) :
    values.length = n ∧ (n ≠ 0 → 0 < first ∧ first - 1 + n ≤ xs.length ∧ xs.length < limit) ∧
    ∀ i < n, values[i]? = xs[first-1+i]? := by
  induction n generalizing first values with
  | zero => simp [readArgs] at ok; subst values; simp
  | succ n ih =>
    simp only [readArgs, guard] at ok
    split at ok
    next valid =>
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨v, cur, rest, tail, rfl⟩ := ok
      obtain ⟨len, bounds, exactAt⟩ := ih tail
      refine ⟨by simp [len], by omega, ?_⟩
      intro i hi
      cases i with
      | zero => simp [cur]
      | succ j =>
        rw [List.getElem?_cons_succ, exactAt j (by omega)]
        congr 1
        omega
    next => change none = some values at ok; contradiction

def operand (wire : Bool) (tag : Nat) (x : Instruction) : Option Argument := do
  if tag = 13 then
    return .call (← readArgs x.arguments (if wire then 2048 else 512) x.arg1.toNat x.imm.toNat)
  if tag ≠ 74 then return .direct x.arg1
  let i := x.arg1.toNat
  guard (i > 0 && i < x.arguments.length && x.arguments.length < (if wire then 2048 else 512))
  return .pair (← x.arguments[i-1]?) (← x.arguments[i]?)

-- Atomic accesses preserve the order byte, or the success order and
-- failure order / RMW selector in their respective field layouts.
def payload (wire : Bool) (tag : Nat) (imm : UInt64) : UInt64 × UInt64 :=
  if tag = 74 ∨ tag = 75 then
    if wire then (imm &&& 255, (imm >>> 12) &&& 15)
    else (imm &&& 15, (imm >>> 4) &&& 15)
  else if 71 ≤ tag ∧ tag ≤ 73 then (imm &&& 255, 0)
  else (imm, 0)

def observe (classify : Input → Nat) (wire : Bool) (x : Instruction) : Row :=
  let t := comparisonTag classify wire x
  let arg := operand wire t x
  let bad := arg.isNone || (wire && t == 13 && (decide (x.dst > 0) != (x.op == 33))) ||
    (wire && t == 74 && ((x.imm >>> 8) &&& 15) != 5)
  ⟨if bad then 255 else t, x.dst, x.arg0, arg.getD (.direct 0),
    payload wire t x.imm, x.erased⟩

def preserves (p : Projection) (source appended : List Instruction) : Bool :=
  compare (source.reverse.map (observe (project p) false))
    (appended.reverse.map (observe (project p) true))

theorem exact_effects {p : Projection} (ok : review p = true)
    {source appended} (passed : preserves p source appended = true) :
    (∀ x ∈ source, valid (observe expected false x)) ∧
    (∀ y ∈ appended, (observe expected true y).tag ≠ 255) ∧
    effects (source.map (observe expected false)) =
      effects (appended.map (observe expected true)) := by
  unfold preserves at passed
  rw [funext (agrees ok)] at passed
  obtain ⟨left, right, eq⟩ := compare_sound passed
  refine ⟨fun x hx => left _ (List.mem_map_of_mem (List.mem_reverse.mpr hx)),
          fun y hy => right _ (List.mem_map_of_mem (List.mem_reverse.mpr hy)), ?_⟩
  simpa [effects, List.map_reverse, List.filter_reverse] using congrArg List.reverse eq

theorem no_effects {p : Projection} (ok : review p = true)
    {source appended} (passed : preserves p source appended = true) :
    effects (source.map (observe expected false)) = [] ↔
      effects (appended.map (observe expected true)) = [] := by
  rw [(exact_effects ok passed).2.2]

theorem resolved {x : Instruction} {wire : Bool}
    (validRow : (observe expected wire x).tag ≠ 255) :
    let t := comparisonTag expected wire x
    t ≠ 255 ∧ (operand wire t x).isSome ∧
      (wire = true → t = 13 → (x.dst > 0 ↔ x.op = 33)) ∧
      (wire = true → t = 74 → ((x.imm >>> 8) &&& 15) = 5) := by
  cases wire <;> simp [observe, Option.isSome_iff_ne_none] at validRow ⊢ <;> grind

theorem control_exact (imm : UInt64) :
    saved 183 (selector 183 imm).val ≠ 255 ↔ imm.toNat = 1 ∨ imm.toNat = 2 := by
  simp [selector, saved]
  omega

theorem activation_exact (imm : UInt64) :
    let sub := ((imm >>> 8) &&& 255).toNat
    saved 131 (selector 131 imm).val ≠ 255 ↔ sub = 0 ∨ 2 ≤ sub ∧ sub ≤ 5 := by
  simp [selector, saved]
  split <;> simp_all

#print axioms read_exact
#print axioms resolved
#print axioms exact_effects
#print axioms no_effects
#print axioms control_exact
#print axioms activation_exact
#print axioms compare_sound

end Omega.Synchronization.Compiler.Publication
