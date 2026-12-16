import PsiMandatory

namespace Omega.Synchronization.Compiler.CallbackReview
open NativeInput (Input)
open Mandatory

-- A slot belongs to an operation in a particular registrar. Neither a
-- signature alone nor a global application index identifies the site.
structure Slot where
  machine : Nat
  operation : Nat
  ordinal : Nat
  deriving DecidableEq

structure Binder where
  slot : Slot
  requirement : String
  synchronous : Bool
  deriving DecidableEq

structure Declaration where
  requirement : String
  owner : String
  contract : List UInt8
  deriving DecidableEq

structure Application where
  slot : Slot
  inbound : Nat
  declaration : Declaration
  body : Nat
  admitted : Bool
  deriving DecidableEq

structure Candidate where
  inbound : Nat
  body : Nat
  deriving DecidableEq

-- Inputs come from the closed module, including all dormant bodies. A
-- body key denotes a complete checked declaration including its contract.
structure Inventory where
  entry : Option Nat
  binders : List Binder
  inbound : Nat → Option Declaration
  bodies : List Nat
  candidates : List Candidate
  applications : List Application

def matchesBinder (b : Binder) (a : Application) : Bool :=
  decide (a.slot = b.slot ∧ a.declaration.requirement = b.requirement ∧ b.synchronous = false)

def valid (m : Inventory) (a : Application) : Bool :=
  a.admitted && decide (m.inbound a.inbound = some a.declaration) &&
  decide (m.bodies.count a.body = 1) && decide (Candidate.mk a.inbound a.body ∈ m.candidates) &&
  m.binders.any (fun b => matchesBinder b a)

def review (m : Inventory) : Bool :=
  m.entry.isNone && decide (m.binders.map Binder.slot).Nodup &&
  decide (m.applications.map Application.slot).Nodup &&
  m.binders.all (fun b => m.applications.any (matchesBinder b)) &&
  m.applications.all (valid m)

theorem complete {m : Inventory} (ok : review m = true) :
    m.entry = none ∧ (m.binders.map Binder.slot).Nodup ∧
    (m.applications.map Application.slot).Nodup ∧
    ∀ b ∈ m.binders, ∃ a ∈ m.applications, a.slot = b.slot ∧
      a.declaration.requirement = b.requirement ∧ b.synchronous = false := by
  simp only [review, Bool.and_eq_true, Option.isNone_iff_eq_none,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, matchesBinder] at ok
  exact ⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ok.1.2⟩

theorem exact_application {m : Inventory} (ok : review m = true)
    {a} (mem : a ∈ m.applications) :
    a.admitted = true ∧ m.inbound a.inbound = some a.declaration ∧
    m.bodies.count a.body = 1 ∧ Candidate.mk a.inbound a.body ∈ m.candidates ∧
    ∃ b ∈ m.binders, a.slot = b.slot ∧
      a.declaration.requirement = b.requirement ∧ b.synchronous = false := by
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 a mem
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, matchesBinder] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

-- The callback row is global. A different entry, a different root's body
-- rows or different provider declarations cannot remove this obligation.
def rows (m : Inventory) (before after : List Input) : List Input :=
  before ++ (if m.applications.isEmpty && m.binders.isEmpty then [] else [.other 152]) ++ after

theorem no_authority {m : Inventory}
    (present : m.binders ≠ [] ∨ m.applications ≠ []) (d : Declarations) (before after : List Input) :
    screen d (rows m before after) = false ∧ publish d (rows m before after) = false := by
  have seen : Input.other 152 ∈ rows m before after := by
    rcases present with h | h <;> simp [rows, List.isEmpty_eq_false_iff.mpr h]
  refine ⟨no_escape (by decide) seen, Bool.eq_false_iff.mpr fun issued => ?_⟩
  have h := publish_safe issued seen (by decide)
  contradiction

-- The policy evaluator accepts a finite set of entry machines on the
-- reviewed in-memory module. All block alternatives are included. Transfers
-- other than direct calls (including cleanup calls) must be rejected.
inductive Op where
  | localStep
  | direct (target : Nat)
  | forbidden
  deriving DecidableEq

structure Policy where
  declared : List Nat
  closure : List Nat
  body : Nat → Option (List Op)
  inventory : Inventory

-- Derive both forbidden sets from the very same applications reviewed
-- above. The producer supplies no separate summary of callback reach.
def Policy.callback (p : Policy) (i : Nat) :=
  p.inventory.applications.any fun a => decide (a.body = i)

def Policy.registrar (p : Policy) (i : Nat) :=
  p.inventory.applications.any fun a => decide (a.slot.machine = i)

def allowed (ids : List Nat) : Op → Bool
  | .localStep => true
  | .direct id => decide (id ∈ ids)
  | .forbidden => false

def closed (p : Policy) : Bool :=
  (p.declared.all fun entry => decide (entry ∈ p.closure)) &&
    p.closure.all fun i =>
      !p.callback i && !p.registrar i &&
        (p.body i).any fun ops => ops.all (allowed p.closure)

inductive Reachable (p : Policy) : Nat → Prop
  | start {entry} (declared : entry ∈ p.declared) : Reachable p entry
  | call {i ops j} (previous : Reachable p i) (body : p.body i = some ops)
      (site : Op.direct j ∈ ops) : Reachable p j

private theorem body_closed {p : Policy} (ok : closed p = true) {i} (mem : i ∈ p.closure) :
    p.callback i = false ∧ p.registrar i = false ∧
    ∃ ops, p.body i = some ops ∧ ∀ op ∈ ops, allowed p.closure op = true := by
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 i mem
  cases b : p.body i <;> simp [b, List.all_eq_true] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem all_paths {p : Policy} (ok : closed p = true) {i} (path : Reachable p i) :
    i ∈ p.closure := by
  induction path with
  | start decl =>
    exact of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 _ decl)
  | call _ body site ih =>
    obtain ⟨ops, eq, good⟩ := (body_closed ok ih).2.2
    rw [body] at eq
    cases eq
    exact of_decide_eq_true (good _ site)

theorem isolated {p : Policy} (ok : closed p = true) {i} (path : Reachable p i) :
    p.callback i = false ∧ p.registrar i = false ∧
    ∃ ops, p.body i = some ops ∧ Op.forbidden ∉ ops := by
  obtain ⟨a, b, ops, body, good⟩ := body_closed ok (all_paths ok path)
  exact ⟨a, b, ops, body, fun bad => Bool.false_ne_true (good _ bad)⟩

-- Every possible path from any admitted policy root is disjoint from
-- both ends of every registration, including sites derived from the ABI.
theorem separation {p : Policy} (checked : review p.inventory = true)
    (ok : closed p = true) {i} (path : Reachable p i) :
    (∀ a ∈ p.inventory.applications, a.body ≠ i ∧ a.slot.machine ≠ i) ∧
    (∀ b ∈ p.inventory.binders, b.slot.machine ≠ i) := by
  obtain ⟨hbody, hreg, _⟩ := isolated ok path
  have regs : ∀ a ∈ p.inventory.applications, a.slot.machine ≠ i := by
    intro a mem eq
    have yes : p.registrar i = true :=
      List.any_eq_true.mpr ⟨a, mem, decide_eq_true eq⟩
    exact Bool.false_ne_true (hreg.symm.trans yes)
  constructor
  · intro a mem
    refine ⟨fun eq => ?_, regs a mem⟩
    have yes : p.callback i = true :=
      List.any_eq_true.mpr ⟨a, mem, decide_eq_true eq⟩
    exact Bool.false_ne_true (hbody.symm.trans yes)
  · intro b mem
    obtain ⟨a, ha, hslot, _⟩ := (complete checked).2.2.2 b mem
    rw [← hslot]
    exact regs a ha

#print axioms separation
#print axioms all_paths
#print axioms isolated

#print axioms complete
#print axioms exact_application
#print axioms no_authority
end Omega.Synchronization.Compiler.CallbackReview
