import PsiReopen

namespace Omega.Synchronization.Compiler.RequestIndex
open LocalPsi Reopen

structure Key where
  machine : Nat
  operation : Nat
  boundary : Nat
  deriving DecidableEq

def sameOp (a b : Key) : Bool :=
  a.machine == b.machine && a.operation == b.operation

-- The selection scan in record_requests.omg matches by owner and operation
-- first. A second reference is ambiguous even if the boundary agrees.
def scan (site : Key) : List Key → Bool → Bool
  | [], found => found
  | row :: rest, found =>
    if !sameOp row site then scan site rest found
    else if found || row.boundary != site.boundary then false
    else scan site rest true

def selected (table : List Key) (site : Key) : Bool :=
  site.machine != 0 && site.operation != 0 && site.boundary != 0 && scan site table false

private theorem scan_iff (site : Key) (table : List Key) (found : Bool) :
    scan site table found = true ↔ table.filter (sameOp · site) = if found then [] else [site] := by
  induction table generalizing found with
  | nil => cases found <;> simp [scan]
  | cons row rest ih =>
    by_cases op : sameOp row site = true
    · have key : row = site ↔ row.boundary = site.boundary := by
        obtain ⟨m,i,b⟩ := row
        obtain ⟨m',i',b'⟩ := site
        simp [sameOp] at op
        simp [op.1,op.2]
      cases found <;> simp [scan, List.filter, op, ih, key]
    · simp [scan, List.filter, op, ih]

theorem unique {table site} (ok : selected table site = true) :
    site.machine ≠ 0 ∧ site.operation ≠ 0 ∧ site.boundary ≠ 0 ∧
    table.filter (sameOp · site) = [site] := by
  simpa [selected, scan_iff, and_assoc] using ok

-- One observation per report row in publication order, including globals
-- and dormant machines. Only a decoded boundary *operation* has a key.
-- A boundary exit also reports 38 but is represented by .other 38.
inductive Observation where
  | call (key : Key)
  | other (tag : Nat)
  deriving DecidableEq

def row : Observation → Nat
  | .call _ => 38
  | .other tag => tag

def key : Observation → Option Key
  | .call k => some k
  | .other _ => none

-- For a nonempty request table, index_request compares the next unused
-- entry and increments seen. The end check demands no unused suffix.
def index (table : List Key) : List Observation → List Key → Bool
  | [], unused => unused.isEmpty
  | .other _ :: rest, unused => index table rest unused
  | .call _ :: _, [] => false
  | .call k :: rest, t :: unused => decide (k = t) && selected table t && index table rest unused

theorem indexed {table observations unused} (ok : index table observations unused = true) :
    observations.filterMap key = unused ∧ ∀ site ∈ unused, selected table site = true := by
  induction observations generalizing unused with
  | nil => cases unused <;> simp_all [index]
  | cons x rest ih =>
    cases x with
    | other => simpa [List.filterMap,key] using ih ok
    | call k =>
      cases unused with
      | nil => contradiction
      | cons t unused =>
        simp only [index, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨⟨rfl,h⟩,tail⟩ := ok
        obtain ⟨eq,all⟩ := ih tail
        simp [key,eq,h]; exact all

private theorem counted {limit n k final total} (xs : List Observation)
    (ok : tally limit (xs.map row) n k = some (final,total)) :
    k + (xs.filterMap key).length ≤ total ∧
    (k + (xs.filterMap key).length = total → ∀ tag, .other tag ∈ xs → tag = 0) := by
  induction xs generalizing n k with
  | nil => simp [tally] at ok; simp [ok]
  | cons x xs ih =>
    simp only [List.map_cons, tally] at ok
    split at ok
    · contradiction
    cases x with
    | call site =>
      simp [row] at ok
      obtain ⟨le,clear⟩ := ih ok.2
      simp [key]
      constructor
      · omega
      · intro h; exact clear (by omega)
    | other tag =>
      by_cases z : tag = 0
      · simp [row,z] at ok
        obtain ⟨le,clear⟩ := ih ok
        simp [List.filterMap,key,z,le]
        exact clear
      · simp [row,z] at ok
        have le := (ih ok.2).1
        simp [List.filterMap,key]
        omega

def check (limit : Nat) (complete slots : Bool) (xs : List Observation) (table : List Key) :=
  matchesCount limit complete slots (xs.map row) table.length &&
    (table.isEmpty || index table xs table)

theorem ordinary {limit complete slots xs} :
    check limit complete slots xs [] = true ↔
    Mandatory.selfHost complete slots (xs.map row) = true ∧ xs.length ≤ limit := by
  simp [check, zero_iff]

theorem exact {limit complete slots xs table} (ok : check limit complete slots xs table = true) :
    xs.filterMap key = table ∧ (∀ tag, .other tag ∈ xs → tag = 0) ∧
    ∀ site ∈ table, site.machine ≠ 0 ∧ site.operation ≠ 0 ∧ site.boundary ≠ 0 ∧
      table.filter (sameOp · site) = [site] := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨count,idx⟩ := ok
  unfold matchesCount at count
  split at count
  · rename_i final total done
    simp only [Bool.and_eq_true, beq_iff_eq] at count
    obtain ⟨le,clear⟩ := counted xs done
    have size : total = table.length := count.1.2
    cases table with
    | nil =>
      simp at size
      have empty : (xs.filterMap key).length = 0 := by omega
      exact ⟨List.length_eq_zero_iff.mp empty,clear (by omega),by simp⟩
    | cons k rest =>
      simp only [List.isEmpty_cons, Bool.false_or] at idx
      obtain ⟨eq,sel⟩ := indexed idx
      exact ⟨eq,clear (by rw [eq, size]; simp),fun site h => unique (sel site h)⟩
  · contradiction

private def a : Key := ⟨1,1,7⟩
private def b : Key := ⟨1,2,7⟩
example : check 4 true true [.other 0,.call a,.call b] [a,b] = true := by decide
example : check 4 true true [.call a,.call b] [b,a] = false := by decide
example : check 4 true true [.call a,.call a] [a,a] = false := by decide
example : check 4 true true [.call a,.call ⟨1,1,8⟩] [a,⟨1,1,8⟩] = false := by decide
example : matchesCount 4 true true [38,38] 2 = true := by decide
example : check 4 true true [.call a,.other 38] [a,b] = false := by decide
example : check 4 true true [.call a,.other 152] [a] = false := by decide
example : check 4 true true [.call a,.other 152] [a,b] = false := by decide
example : check 4 true false [.other 0] [] = true := by decide
example : check 1 true true [.call a,.call b] [a,b] = false := by decide

#print axioms unique
#print axioms indexed
#print axioms ordinary
#print axioms exact
end Omega.Synchronization.Compiler.RequestIndex
