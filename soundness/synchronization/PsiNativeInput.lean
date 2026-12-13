import PsiHostedAdmission

namespace Omega.Synchronization.Compiler.NativeInput
open Serial Compatibility

-- Preserve the origin of a row. Tag 121 by itself cannot distinguish
-- a may-block declaration from an actual suspension.
inductive Input where
  | other (tag : UInt8)
  | mayBlock
  | call (boundary : Nat)
  | exit (boundary : Nat)
  deriving DecidableEq

def tag : Input → Nat
  | .other t => t.toNat
  | .mayBlock => 121
  | .call _ | .exit _ => 38

def reviewed : Input → Bool
  | .other 0 | .mayBlock | .call _ | .exit _ => true
  | .other _ => false

-- The driver retains the first unsupported input. Later bodies cannot
-- clear it. Component admission traverses a fresh module.
def first (prior : Option Input) : List Input → Option Input
  | [] => prior
  | r :: rs => first (if !reviewed r && prior.isNone then some r else prior) rs

theorem passes (prior : Option Input) (xs : List Input) :
    first prior xs = none ↔ prior = none ∧ ∀ r ∈ xs, reviewed r = true := by
  induction xs generalizing prior with
  | nil => simp [first]
  | cons r rs ih =>
    cases prior <;> cases h : reviewed r <;> simp [first, ih, h]

theorem refusal {xs} {t : UInt8} (occurs : Input.other t ∈ xs) (bad : t ≠ 0) :
    first none xs ≠ none := by
  intro ok
  have accepted := ((passes _ _).mp ok).2 _ occurs
  simp [reviewed] at accepted

theorem automatic {xs : List Input} {summary : Summary}
    (neutral : check summary (xs.map tag) = true) : first none xs = none := by
  refine (passes _ _).mpr ⟨rfl, fun r mem => ?_⟩
  have zero := (absence_iff.mp neutral).2.2 _ (List.mem_map_of_mem mem)
  cases r with
  | other t =>
    have eq : t = 0 := UInt8.toNat_inj.mp zero
    subst t; rfl
  | _ => rfl

-- Only bodies with no provider obligations obtain a serial execution
-- result here. Calls and exits must be discharged at binding time.
def independent : Input → Bool
  | .other _ | .mayBlock => true
  | .call _ | .exit _ => false

def localRow (r : Input) : Row :=
  (tag r, match r with | .mayBlock => 1 | _ => 0)

theorem local_check {xs : List Input} (nonempty : xs ≠ [])
    (ok : first none xs = none) (localOnly : xs.all independent = true) :
    accepts (xs.map tag) (xs.map localRow) = true := by
  refine exact_rows.mpr ⟨by simpa using nonempty, by simp [Function.comp_def, localRow], ?_⟩
  intro row mem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  have free := List.all_eq_true.mp localOnly r hr
  cases r with
  | other t =>
    by_cases h : t = 0
    · subst t; decide
    · exact False.elim (refusal hr h ok)
  | mayBlock => decide
  | _ => contradiction

theorem local_safe {xs : List Input} (nonempty : xs ≠ [])
    (ok : first none xs = none) (localOnly : xs.all independent = true)
    (env : Environment) {s} (path : Reachable env (xs.map localRow) s) :
    s ≠ .internal ∧ s ≠ .reentered :=
  serial_safe (local_check nonempty ok localOnly) env path

-- The interpreter assigns a fixed origin to every ordinary input.
-- Only typed calls and exits can obtain evidence from a provider.
def boundRow (r : Input × Nat) : Row :=
  (tag r.1, match r.1 with
   | .other t => if t = 0 then 0 else 255
   | .mayBlock => 1
   | .call _ | .exit _ => r.2)

-- Repeating the shared screen at raw invocation preserves every hosted
-- admission on the same rows, even if a body is outside the live set.
theorem hosted_passes {rules p live} {rows : List (Input × Nat)}
    (table : Hosted.review rules = true) (ok : Hosted.check rules p live = true)
    (same : rows.map boundRow = p.bodies.flatMap Body.rows) :
    first none (rows.map Prod.fst) = none := by
  simp only [Hosted.check, Hosted.checkRows, Bool.and_eq_true, List.all_eq_true] at ok
  refine (passes _ _).mpr ⟨rfl, ?_⟩
  intro r mem
  obtain ⟨⟨input, fact⟩, occurs, rfl⟩ := List.mem_map.mp mem
  have present := List.mem_map_of_mem (f := boundRow) occurs
  rw [same] at present
  obtain ⟨body, member, inside⟩ := List.mem_flatMap.mp present
  have known := (Hosted.row_iff table _ _).mp ((ok.2 body member).1.2 _ inside)
  cases input with
  | other t =>
    by_cases zero : t = 0
    · subst t; rfl
    · simp [boundRow, zero, decode] at known
  | _ => rfl

#print axioms hosted_passes
#print axioms passes
#print axioms refusal
#print axioms automatic
#print axioms local_check
#print axioms local_safe
end Omega.Synchronization.Compiler.NativeInput
