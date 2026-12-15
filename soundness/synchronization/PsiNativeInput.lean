import PsiHostedAdmission

namespace Omega.Synchronization.Compiler.NativeInput
open Serial Compatibility

-- Preserve the origin of a row. Tag 121 by itself cannot distinguish
-- a may-block declaration from an actual suspension.
inductive Input where
  | other (tag : UInt8)
  | mayBlock
  | callerTransfer
  | atomic (kind : Access)
  | catalogCall
  | call (boundary : Nat)
  | exit (boundary : Nat)
  deriving DecidableEq

def tag : Input → Nat
  | .other t => t.toNat
  | .mayBlock => 121
  | .callerTransfer => 127
  | .atomic a => a.tag
  | .catalogCall => 111
  | .call _ | .exit _ => 38

def reviewed : Input → Bool
  | .other 0 | .callerTransfer | .mayBlock | .atomic _ | .catalogCall | .call _ | .exit _ => true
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
  | .other _ | .mayBlock | .atomic _ => true
  | .callerTransfer | .catalogCall | .call _ | .exit _ => false

def localRow (r : Input) : Row :=
  (tag r, match r with | .mayBlock => 1 | .atomic _ => 9 | _ => 0)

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
  | atomic a => cases a <;> decide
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
   | .atomic _ => 9
   | .catalogCall => 10
   | .callerTransfer => 14
   | .call _ | .exit _ => r.2)

-- Repeating the shared screen at raw invocation preserves every hosted
-- admission on the same rows, even if a body is outside the live set.
theorem hosted_passes {rules p live} {rows : List (Input × Nat)}
    (table : Hosted.review rules = true) (ok : Hosted.check rules p live = true)
    (same : rows.map boundRow = p.bodies.flatMap Body.rows) :
    first none (rows.map Prod.fst) = none := by
  replace ok := ((Bool.and_eq_true _ _).mp ok).2
  simp only [Hosted.checkRows, Bool.and_eq_true, List.all_eq_true] at ok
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

-- An ABI policy may share a module with the program it prepares. Its
-- entry must differ from the default. Hardware, provider and suspension
-- rows must be absent on every path from that entry. Unknown rows and
-- global effects are always fatal. An empty body emits an unknown row.
def isolated (main : Option Nat) (entry : Nat) (globals : List Row)
    (bs : List Body) (live : Nat → Bool) : Bool :=
  let ids := bs.map Body.id
  decide (main ≠ some entry) && globals.isEmpty && live entry && ids.contains entry &&
    bs.all fun b =>
      !b.rows.isEmpty &&
      b.calls.all (fun t => !live b.id || (live t && ids.contains t)) &&
      b.rows.all (fun r => decide (r.1 ≠ 255) &&
        (!live b.id || decide (r = (0, 0) ∨ r = (121, 1))))

variable {main : Option Nat} {entry : Nat} {globals : List Row} {bs : List Body} {live : Nat → Bool}

theorem isolated_local (ok : isolated main entry globals bs live = true)
    {b : Body} (called : Called entry bs b.id) (member : b ∈ bs)
    {r} (row : r ∈ b.rows) :
    main ≠ some entry ∧ globals = [] ∧ (r = (0,0) ∨ r = (121,1)) := by
  simp only [isolated, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at ok
  have included : ∀ {id}, Called entry bs id → live id = true := by
    intro id path
    induction path with
    | start => exact ok.1.1.2
    | @indirect b _ _ present site _ _ ih =>
      have impossible := ((ok.2 b present).2 _ site).2
      simp [ih] at impossible
    | @call caller target _ present edge ih =>
      have closed := (ok.2 caller present).1.2 target edge
      simp [ih] at closed
      exact closed.1
  refine ⟨ok.1.1.1.1, ok.1.1.1.2, ?_⟩
  simpa [included called] using ((ok.2 b member).2 r row).2

theorem isolated_safe (ok : isolated main entry globals bs live = true)
    (env : Environment) {s} (path : Reachable env (selected bs live) s) :
    s ≠ .internal ∧ s ≠ .reentered := by
  apply serial_safe (xs := (selected bs live).map Prod.fst) _ env path
  apply exact_rows.mpr
  simp only [isolated, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨?_, rfl, ?_⟩
  · obtain ⟨b, member, same⟩ := List.mem_map.mp (List.contains_iff_mem.mp ok.1.2)
    have present : b ∈ bs.filter (fun b => live b.id) :=
      List.mem_filter.mpr ⟨member, same.symm ▸ ok.1.1.2⟩
    obtain ⟨r, row⟩ := List.exists_mem_of_ne_nil b.rows (by simpa using (ok.2 b member).1.1)
    have occurs : r ∈ selected bs live := List.mem_flatMap.mpr ⟨b, present, row⟩
    exact List.ne_nil_of_mem (List.mem_map_of_mem (f := Prod.fst) occurs)
  · intro r mem
    obtain ⟨b, present, row⟩ := List.mem_flatMap.mp mem
    obtain ⟨member, active⟩ := List.mem_filter.mp present
    have h := ((ok.2 b member).2 r row).2
    simp [active] at h
    rcases h with rfl | rfl <;> decide

#print axioms isolated_local
#print axioms isolated_safe
#print axioms hosted_passes
#print axioms passes
#print axioms refusal
#print axioms automatic
#print axioms local_check
#print axioms local_safe
end Omega.Synchronization.Compiler.NativeInput
