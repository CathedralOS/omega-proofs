import PsiCliPreflight

namespace Omega.Synchronization.Compiler.CliDescriptors
open CliServices CliPreflight

-- The guest index, owned OS descriptor and open file description are
-- three different names. Duplication can share a description, including
-- one already holding a lock. No disjointness of descriptions is assumed.
structure File where
  native : Nat
  description : Nat
  deriving DecidableEq

inductive Slot where
  | standard | free | uncertain | opened (file : File)
  deriving DecidableEq

abbrev Table := Nat → Slot

def initial : Table := fun i => if i < 3 then .standard else .free

def put (s : Table) (i : Nat) (slot : Slot) : Table :=
  fun j => if j = i then slot else s j

-- Overapproximate lowest-free selection by any free slot. An error
-- before removal leaves the table unchanged. After an uncertain close
-- the guest slot is a tombstone, even if its OS number is recycled.
inductive Step : Table → Table → Prop where
  | unchanged (s) : Step s s
  | retire {s : Table} {i} : s i = .standard → Step s (put s i .free)
  | close {s : Table} {i f} (success : Bool) : s i = .opened f →
      Step s (put s i (if success then .free else .uncertain))
  | issue {s : Table} {i} (f : File) : s i = .free →
      (∀ j g, s j = .opened g → f.native ≠ g.native) →
      Step s (put s i (.opened f))

-- Freshness concerns only simultaneously owned raw numbers. It is a
-- contract on successful kernel allocation of an OwnedFd, not an
-- assumption that locking or descriptor calls are deadlock-free.
inductive Reach : Table → Prop where
  | start : Reach initial
  | next {s t} : Reach s → Step s t → Reach t

def Unique (s : Table) := ∀ i j f g,
  s i = .opened f → s j = .opened g → f.native = g.native → i = j

private theorem remove {s : Table} (ok : Unique s) (i : Nat) (a : Slot)
    (empty : ∀ f, a ≠ .opened f) : Unique (put s i a) := by
  intro j k f g x y eq
  unfold put at x y
  split at x
  · exact (empty f x).elim
  split at y
  · exact (empty g y).elim
  exact ok j k f g x y eq

theorem unique {s} (r : Reach s) : Unique s := by
  induction r with
  | start =>
    intro i j f g h
    unfold initial at h
    split at h <;> contradiction
  | next _ step ih =>
    cases step with
    | unchanged => exact ih
    | retire => exact remove ih _ _ (by simp)
    | close success _ => exact remove ih _ _ (by cases success <;> simp)
    | @issue i a _ fresh =>
      intro j k f g x y eq
      unfold put at x y
      by_cases h : j = i
      · subst j
        simp only [ite_true,Slot.opened.injEq] at x
        subst f
        split at y
        · exact (by assumption : k = i).symm
        · exact (fresh k g y eq).elim
      · simp only [h,ite_false] at x
        split at y
        · cases y
          exact (fresh j f x eq.symm).elim
        · exact ih j k f g x y eq

inductive Later : Table → Table → Prop where
  | refl (s) : Later s s
  | next {a b c} : Later a b → Step b c → Later a c

theorem irreversible {s t i} (later : Later s t) :
    (s i = .uncertain → t i = .uncertain) ∧ (t i = .standard → s i = .standard) := by
  induction later with
  | refl => exact ⟨id,id⟩
  | next _ step ih =>
    cases step with
    | unchanged => exact ih
    | @retire j _ | @issue j _ _ _ =>
      by_cases h : i = j
      · subst j; simp [put]; grind
      · simpa [put,h] using ih
    | @close j _ success _ =>
      by_cases h : i = j
      · subst j; cases success <;> simp [put] <;> grind
      · simpa [put,h] using ih

-- A free or negative descriptor becomes EBADF. Modeled streams and
-- uncertain closes are refused by LinuxFilesystem::descriptor. Only
-- the current occupant of a guest slot can supply an OS descriptor.
inductive Route where
  | stream (index : Nat)
  | native (file : File)
  | rejected
  deriving DecidableEq

def lookup (s : Table) (fd : Int) : Route :=
  if fd < 0 then .rejected else
    match s fd.toNat with
    | .opened f => .native f
    | _ => .rejected

def io (s : Table) (write : Bool) (fd : Int) : Route :=
  if (if write then (fd == 1 || fd == 2) else fd == 0) && s fd.toNat == .standard
  then .stream fd.toNat else lookup s fd

theorem provenance {s : Table} {write : Bool} {fd : Int} {f : File} :
    io s write fd = .native f ↔ 0 ≤ fd ∧ s fd.toNat = .opened f := by
  unfold io lookup
  generalize (if write then (fd == 1 || fd == 2) else fd == 0) = isStream
  split
  · rename_i stream
    have standard := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp stream).2
    simp [standard]
  · split
    · rename_i negative
      simp [Int.not_le.mpr negative]
    · rename_i ge
      cases s fd.toNat <;> simp [Int.not_lt.mp ge]

theorem reused {s : Table} {i : Nat} (gone : s i ≠ .standard) {t} (later : Later s t) (write : Bool) :
    io t write i = lookup t i ∧ ∀ n, io t write i ≠ .stream n := by
  have h : t i ≠ .standard := fun bad => gone ((irreversible later).2 bad)
  simp [io,h,lookup,show ¬ (i : Int) < 0 by omega]
  cases t i <;> simp

-- These two calls specify the intended stream. After retirement, its
-- number can identify a file instead. Do not claim that writing to a
-- standard descriptor number always reaches a modeled stream.
theorem output {src pub lockfile pin} (t : Ticket src pub lockfile pin) (s : Table)
    (err : Bool) :
    let r := if err then CliStreams.stderr else CliStreams.stdout
    let fd := if err then 2 else 1
    ∃ bodies, CliStreams.decode pub r = some (fd,bodies) ∧
      CliStreams.Exact t.program.code r t.plan.table bodies ∧
      io s true fd = if s fd = .standard then .stream fd else lookup s fd := by
  obtain ⟨out,errOk,_⟩ := streams t
  cases err
  · obtain ⟨b,read,route⟩ := CliStreams.operand out
    exact ⟨b,read,route,by simp [io]⟩
  · obtain ⟨b,read,route⟩ := CliStreams.operand errOk
    exact ⟨b,read,route,by simp [io]⟩

def lock (s : Table) (holders : List Holder) (fd : Int) (flags : Nat) : Result :=
  match lookup s fd with
  | .native f => lockResult holders f.description flags
  | _ => .error

-- Tie the proof to the actual operand and mandatory graph. Quantify
-- over every possible descriptor value, history, alias and holder set.
theorem nonwaiting {src pub lockfile pin} (t : Ticket src pub lockfile pin) :
    ∃ flags bodies, CliFlock.decode .hosted pub = some (flags,bodies) ∧
      t.plan.table.lookup (Control.slotKey 327 false) = some (4,0) ∧
      ∀ table holders fd, lock table holders fd flags ≠ .waiting := by
  obtain ⟨_,_,flags,bodies,decoded,_,_,_,binding,_,safe⟩ :=
    CliFlock.nonwaiting (bound t).2.2.2.2.2.2.2.2.1
  refine ⟨flags,bodies,decoded,binding,?_⟩
  intro table holders fd
  unfold lock
  split
  · exact safe holders _
  · simp

#print axioms unique
#print axioms irreversible
#print axioms provenance
#print axioms reused
#print axioms output
#print axioms nonwaiting
end Omega.Synchronization.Compiler.CliDescriptors
