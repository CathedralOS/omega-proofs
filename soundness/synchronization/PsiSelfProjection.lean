import PsiSerialDispatch

namespace Omega.Synchronization.Compiler.SelfProjection

-- Semantics of the first-match fragment used by the self-host classifier.
-- Ranges are inclusive. None on the right hand side returns the input tag.
structure Rule where
  ranges : List (Nat × Nat)
  result : Option Nat

def evaluate (rules : List Rule) (op : Nat) : Nat :=
  match rules.find? (fun r => r.ranges.any fun (lo, hi) => lo ≤ op && op ≤ hi) with
  | some rule => rule.result.getD op
  | none => 255

-- Review decisions for the two different byte vocabularies. In particular
-- 170 is MakeRecord in a saved body and LockAcquire in compiler Psi.
def source (n : Nat) : Nat :=
  if n = 13 ∨ n = 58 then 38
  else if n = 38 ∨ 71 ≤ n ∧ n ≤ 78 ∨ n = 111 ∨ 121 ≤ n ∧ n ≤ 126 ∨
      132 ≤ n ∧ n ≤ 138 ∨ 140 ≤ n ∧ n ≤ 157 ∨ 170 ≤ n ∧ n ≤ 176 then n
  else if n > 180 ∨ 107 ≤ n ∧ n ≤ 109 ∨ n = 139 ∨ n = 158 ∨ n = 159 then 255
  else 0

def saved (n event : Nat) : Nat :=
  if n = 93 then [255, 71, 72, 75, 73, 74, 74][event]?.getD 255
  else if n = 131 then
    if event = 0 then 121 else if 2 ≤ event ∧ event ≤ 5 then 124 else 255
  else if n = 183 then if event = 1 ∨ event = 2 then 123 else 255
  else if 188 ≤ n ∧ n ≤ 191 then n - 18
  else if 133 ≤ n ∧ n ≤ 137 then 141
  else if [33, 34, 35, 185].contains n then 38
  else if [36, 121, 126].contains n then 141
  else if [127, 129, 130].contains n then 125
  else if [1, 2, 3, 5, 9, 56, 62, 63, 65, 66, 69, 99, 101, 104, 115,
      122, 123, 125, 138, 184, 186, 187, 192].contains n ∨
      11 ≤ n ∧ n ≤ 16 ∨ 19 ≤ n ∧ n ≤ 28 ∨ 42 ≤ n ∧ n ≤ 47 ∨
      141 ≤ n ∧ n ≤ 143 ∨ 147 ≤ n ∧ n ≤ 152 ∨ 155 ≤ n ∧ n ≤ 181 then 0
  else ([(119, 76), (128, 126), (139, 111), (145, 77), (146, 78),
         (153, 156), (154, 150), (182, 122)].lookup n).getD 255

def terminator (n : Nat) : Nat :=
  if n = 17 then 38 else if [2, 4, 13, 14, 15].contains n then 0 else 255

structure Projection where
  compiler : List Rule
  wire : List Rule
  atomic : List Rule
  activation : List Rule
  control : List Rule
  term : List Rule

inductive Input where
  | op (tag : UInt8)
  | instruction (tag : UInt8) (event : Fin 256)
  | ending (tag : UInt8)

def selector (t : UInt8) (imm : UInt64) : Fin 256 :=
  if t = 183 then ⟨min imm.toNat 255, by omega⟩
  else if t = 93 then ⟨((imm >>> 8) &&& 15).toNat, by
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩
  else ⟨((imm >>> 8) &&& 255).toNat, by
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

def compilerInput (op : UInt8) (imm : UInt64) : Input :=
  if op = 124 then .instruction 131 (selector 131 imm)
  else if op = 123 then .instruction 183 (selector 183 imm)
  else .op op

def wireTag (p : Projection) (n e : Nat) : Nat :=
  if n = 131 then evaluate p.activation e
  else if n = 183 then evaluate p.control e
  else if n = 93 then evaluate p.atomic e
  else evaluate p.wire n

def project (p : Projection) : Input → Nat
  | .op t => evaluate p.compiler t.toNat
  | .instruction t e => wireTag p t.toNat e.val
  | .ending t => evaluate p.term t.toNat

def expected : Input → Nat
  | .op t => source t.toNat
  | .instruction t e => saved t.toNat e.val
  | .ending t => terminator t.toNat

def review (p : Projection) : Bool :=
  (List.range 256).all fun n =>
    evaluate p.compiler n == source n && evaluate p.term n == terminator n &&
      (List.range 256).all fun e => wireTag p n e == saved n e

theorem agrees {p : Projection} (ok : review p = true) (i : Input) :
    project p i = expected i := by
  simp only [review, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at ok
  cases i with
  | op t => exact (ok t.toNat t.toNat_lt).1.1
  | ending t => exact (ok t.toNat t.toNat_lt).1.2
  | instruction t e => exact (ok t.toNat t.toNat_lt).2 e.val e.isLt

theorem no_omission {p : Projection} (ok : review p = true) {xs : List Input}
    {r : Compatibility.Summary} (neutral : Compatibility.check r (xs.map (project p)) = true)
    {i : Input} (mem : i ∈ xs) : expected i = 0 := by
  rw [← agrees ok]
  exact (Compatibility.absence_iff.mp neutral).2.2 _ (List.mem_map_of_mem mem)

-- A call through either saved result convention can be redirected by
-- installation. The compiler cannot decide it is local from its opcode.
theorem project_call {p : Projection} (ok : review p = true) (value : Bool) (e : Fin 256) :
    project p (.op 13) = 38 ∧
    project p (.instruction (if value then 33 else 34) e) = project p (.op 13) := by
  simp only [agrees ok]
  cases value <;> exact ⟨rfl, rfl⟩

-- Every branch of maybe_host returning a service, native provider,
-- or build request requires one of these four opcodes. Allow arbitrary
-- resolution, including metadata changed after publication.
def handoff (t : UInt8) (effect : Nat) (resolved : Bool) : Bool :=
  let candidate := t == 33 || t == 34 || t == 35 || t == 185
  if candidate && effect != 38 then false else candidate && resolved

theorem handoff_row {p : Projection} (ok : review p = true) {xs : List Input}
    {op : UInt8} {e : Fin 256} {resolved : Bool} (row : .instruction op e ∈ xs)
    (sent : handoff op (project p (.instruction op e)) resolved = true) :
    expected (.instruction op e) = 38 ∧
    ∀ report, Compatibility.check report (xs.map (project p)) = false := by
  unfold handoff at sent
  simp only [agrees ok] at sent
  split at sent
  · contradiction
  next h =>
    have candidate := (Bool.and_eq_true _ _ |>.mp sent).1
    simp [candidate] at h
    refine ⟨h, fun report => Bool.eq_false_iff.mpr (fun neutral => ?_)⟩
    have zero := no_omission ok (r := report) neutral row
    omega

-- Connect the interpreted source clauses to the common serial checker.
-- The path is expressed using the reviewed meanings, independent of which
-- equivalent classifier the self-host producer uses.
theorem neutral_safe {p : Projection} (ok : review p = true) {xs : List Input}
    {r : Compatibility.Summary} (neutral : Compatibility.check r (xs.map (project p)) = true)
    (env : Serial.Environment) {s}
    (path : Serial.Reachable env (Serial.neutralRows (xs.map expected)) s) :
    s ≠ .internal ∧ s ≠ .reentered := by
  rw [funext (agrees ok)] at neutral
  exact Serial.neutral_safe neutral env path

-- A direct caller selects a saved instruction without a continuation or
-- provider contract. Only a zero result on its own tag and immediate
-- permits this route. Repeated choices need not follow a single CFG.
def leaf (args : UInt8 × UInt64) : Input :=
  .instruction args.1 (selector args.1 args.2)

theorem leaf_safe {p : Projection} (ok : review p = true)
    {ops : List (UInt8 × UInt64)} (ne : ops ≠ [])
    (passed : ∀ a ∈ ops, project p (leaf a) = 0) (env : Serial.Environment) {s}
    (path : Serial.Reachable env (Serial.neutralRows ((ops.map leaf).map expected)) s) :
    s ≠ .internal ∧ s ≠ .reentered := by
  apply neutral_safe ok (r := Compatibility.summarize ((ops.map leaf).map (project p))) _ env path
  refine Compatibility.absence_iff.mpr ⟨rfl, by simpa using ne, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
  exact passed a ha

-- Including every member of the 21-tag synchronization inventory here
-- only establishes detection. It does not establish operation safety.
theorem detects {n : Nat} (sync : 71 ≤ n ∧ n ≤ 76 ∨ 121 ≤ n ∧ n ≤ 126 ∨
    n = 147 ∨ n = 148 ∨ 170 ≤ n ∧ n ≤ 176) : source n = n ∧ source n ≠ 0 := by
  unfold source
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

#print axioms project_call
#print axioms handoff_row
#print axioms agrees
#print axioms no_omission
#print axioms detects
#print axioms neutral_safe
#print axioms leaf_safe
end Omega.Synchronization.Compiler.SelfProjection
