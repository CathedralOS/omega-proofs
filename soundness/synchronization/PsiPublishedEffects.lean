import PsiSelfProjection

namespace Omega.Synchronization.Compiler.Publication

open SelfProjection

-- The cursor lists start at the last checked instruction and the last
-- appended operation. A prefix from an earlier machine is never an input.
inductive Argument where
  | direct (value : UInt64)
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
  (71 ≤ t && t ≤ 76) || (121 ≤ t && t ≤ 126) || t == 147 || t == 148 ||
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

def operand (wire : Bool) (tag : Nat) (x : Instruction) : Option Argument := do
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
  let t := classify (if wire then fromWire x else fromCompiler x)
  let arg := operand wire t x
  let bad := arg.isNone || (wire && t == 74 && ((x.imm >>> 8) &&& 15) != 5)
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
    let t := expected (if wire then fromWire x else fromCompiler x)
    t ≠ 255 ∧ (operand wire t x).isSome ∧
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

#print axioms resolved
#print axioms exact_effects
#print axioms no_effects
#print axioms control_exact
#print axioms activation_exact
#print axioms compare_sound

end Omega.Synchronization.Compiler.Publication
