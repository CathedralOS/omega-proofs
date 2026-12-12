import Entry
import Replay
import Readers
import Refinement

namespace Omega.Synchronization.Assembly
open Replay

-- A declaration number alone is not an identity across separate replays.
-- Model a retained image by its live lookup, with no constraint on unused rows.
structure Image where
  root : Nat
  selection : Providers
  scope : Readers.Scope
  lookup : Nat → Option Body

structure Part where
  root : Nat
  selection : Providers
  scope : Readers.Scope
  decl : Nat
  body : Body
  graph : Order.Graph
  irq : Interrupt.Summary
  worker : Workers.Code

def sameScope (saved current : Readers.Scope) : Nat → Bool
  | 0 => true
  | n+1 => if saved n != current n then false else sameScope saved current n

theorem scope_exact (saved current : Readers.Scope) (n : Nat) :
    sameScope saved current n = true ↔ ∀ i < n, saved i = current i := by
  induction n with
  | zero => simp [sameScope]
  | succ n ih =>
    rw [sameScope]
    by_cases e : saved n = current n
    · simp [e, ih, Nat.forall_lt_succ_right]
    · simp [e, Nat.forall_lt_succ_right]

def compatible (oldBound newBound providers retained : Bool) (root : Nat)
    (scope body : Bool) : Bool :=
  let selection := (!oldBound && !newBound) || providers
  selection && retained && (root == 0 || (scope && body))

def lookupOK (saved : Image) (p : Part) :=
  (saved.lookup p.decl).any fun b => sameBody b p.body

def update (first : Bool) (root : Nat) (fits copied : Bool) :=
  if !first then fits else if root != 0 then copied else true

def passes (saved : Image) (old p : Part) :=
  compatible saved.selection.bound p.selection.bound
    (sameProviders saved.selection p.selection)
    (retains p.graph old.graph p.irq old.irq true) p.root
    (sameScope saved.scope p.scope 64) (lookupOK saved p)

def Agrees (saved : Image) (p : Part) : Prop :=
  p.root = saved.root ∧
  ((saved.selection.bound = false ∧ p.selection.bound = false) ∨ saved.selection = p.selection) ∧
  (p.root ≠ 0 → saved.lookup p.decl = some p.body ∧
    ∀ i < 64, saved.scope i = p.scope i)

theorem next_agrees {saved : Image} {old p : Part}
    (root : p.root = saved.root) (ok : passes saved old p = true) : Agrees saved p := by
  simp only [passes, compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    providers_exact, beq_iff_eq, scope_exact] at ok
  refine ⟨root, ok.1.1.imp_right (fun eq => eq.2.2), ?_⟩
  intro active
  obtain ⟨scope, body⟩ := ok.2.resolve_left active
  refine ⟨?_, scope⟩
  unfold lookupOK at body
  cases e : saved.lookup p.decl <;> simp [e, body_exact] at body ⊢
  exact body

def effective (p : Part) := Interrupt.augment p.graph p.irq

-- Each body contributes its own checked worker fragment. Ranks may be
-- recomputed on each append and need not be consistent between appends.
def Checked (p : Part) : Prop :=
  Order.closed (effective p) = true ∧ Interrupt.disjoint p.irq = true ∧
  Extraction.scan (effective p) 0 [] p.worker = true

inductive Built (saved : Image) : List Part → Part → Prop where
  | start {p} : Agrees saved p → Checked p → Built saved [p] p
  | append {parts old p} : Built saved parts old → p.root = saved.root →
      update false p.root (passes saved old p) false = true → Checked p →
      Built saved (p :: parts) p

theorem all_agree {saved parts last} (run : Built saved parts last) :
    ∀ p ∈ parts, Agrees saved p := by
  induction run with
  | start agrees _ => simpa using agrees
  | append _ root pass _ ih =>
    exact List.forall_mem_cons.mpr ⟨next_agrees root pass, ih⟩

private theorem transfer {saved old p} (pass : passes saved old p = true)
    {x y} (before : Order.indexed (effective old) x y = true) :
    Order.indexed (effective p) x y = true := by
  simp only [passes, compatible, Bool.and_eq_true] at pass
  simp only [Order.indexed, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at before ⊢
  have cover := keeps_dependencies pass.1.2 before.1.1.1.1 before.1.1.1.2
  rw [covers, beq_iff_eq] at cover
  refine ⟨before.1, ?_⟩
  intro empty
  apply before.2
  unfold effective at *
  rw [← cover, BitVec.and_comm ((Interrupt.augment p.graph p.irq).edges x), BitVec.and_assoc, empty]
  exact BitVec.and_zero

theorem edges_kept {saved parts last} (run : Built saved parts last) :
    ∀ p ∈ parts, Checked p ∧ ∀ x y, Order.indexed (effective p) x y = true →
      Order.indexed (effective last) x y = true := by
  induction run with
  | start _ checked =>
    exact List.forall_mem_cons.mpr ⟨⟨checked, fun _ _ e => e⟩, by simp⟩
  | append _ _ pass checked ih =>
    refine List.forall_mem_cons.mpr ⟨⟨checked, fun _ _ e => e⟩, ?_⟩
    intro p mem
    exact ⟨(ih p mem).1, fun x y e => transfer pass ((ih p mem).2 x y e)⟩

private theorem more {a b : Nat → Nat → Bool}
    (lift : ∀ x y, a x y = true → b x y = true)
    (code : Workers.Code) (held sent : List Nat)
    (before : Workers.verify a held sent code = true) :
    Workers.verify b held sent code = true := by
  induction code generalizing held sent <;>
    simp only [Workers.verify, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at before ⊢
  case done => exact before
  case acquire x _ ih => exact ⟨fun y h => lift _ _ (before.1 y h), ih _ _ before.2⟩
  case release _ _ ih => exact ⟨before.1, ih _ _ before.2⟩
  case attempt _ _ _ yes no => exact ⟨before.1.imp_right (yes _ _), no _ _ before.2⟩
  case branch _ _ yes no => exact ⟨yes _ _ before.1, no _ _ before.2⟩
  case publish _ _ ih => exact ih _ _ before
  case wait _ _ ih => exact ⟨before.1, ih _ _ before.2⟩

theorem coverage {saved parts last} (run : Built saved parts last)
    {n : Nat} {program : Fin n → Workers.Code}
    (included : ∀ i, ∃ p ∈ parts, (program i) = p.worker) :
    Workers.checkEdges (Order.indexed (effective last)) program = true := by
  apply List.all_eq_true.mpr
  intro i _
  obtain ⟨p, mem, code⟩ := included i
  obtain ⟨checked, kept⟩ := edges_kept run p mem
  have single : Extraction.check (effective p) (fun _ : Fin 1 => p.worker) = true :=
    List.all_eq_true.mpr fun _ _ => checked.2.2
  rw [code]
  exact more kept _ _ _ (List.all_eq_true.mp (Extraction.coverage single) 0 (by decide))

theorem deadlock_free {saved parts last} (run : Built saved parts last)
    {n : Nat} {program : Fin n → Workers.Code}
    (included : ∀ i, ∃ p ∈ parts, program i = p.worker)
    {state : Workers.State n} (path : Workers.Reaches program state)
    (group : Fin n → Prop)
    (blocked : ∀ worker, group worker → Workers.Blocked state group worker) :
    ∀ worker, ¬ group worker := by
  have ordered : Order.closed (effective last) = true := by
    cases run with
    | start _ checked | append _ _ _ checked => exact checked.1
  exact Order.deadlock_free ordered (coverage run included) path group blocked

theorem compiled {saved parts last} (run : Built saved parts last)
    {n : Nat} {program : Fin n → Workers.Code}
    (included : ∀ i, ∃ p ∈ parts, program i = p.worker)
    {impl : Refinement.System} (sim : Refinement.Simulation impl (Refinement.workers program)) :
    Refinement.Free impl := by
  apply Refinement.preserves sim
  intro state path group blocked
  have reachable : Workers.Reaches program state := by
    clear blocked
    induction path with
    | refl => exact .start
    | next _ step ih =>
      obtain ⟨active, runs, others⟩ := step
      exact .step ih active runs others
  exact deadlock_free run included reachable group blocked

#print axioms scope_exact
#print axioms next_agrees
#print axioms all_agree
#print axioms edges_kept
#print axioms coverage
#print axioms deadlock_free
#print axioms compiled
end Omega.Synchronization.Assembly
