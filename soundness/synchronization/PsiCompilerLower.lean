import PsiCompilerSource

namespace Omega.Synchronization.Compiler
open Psi

-- The last load checks the local value. It may only be compiled as a
-- wait once we have proved it cannot observe false. Fences have no
-- other observer in this nonescaping, single-worker source language.
def lower : Body → List Op
  | [] => [.wait 1]
  | .fence :: xs => lower xs
  | _ :: xs => .publish 1 :: lower xs

def reference (body : Body) : ByteArray :=
  (String.join (body.map fun e => if writes e then "complete:1 " else "") ++
    "wait:1 return\n").toUTF8

inductive Local where
  | pending (rest : Body) (value : Bool)
  | done
  | trap

inductive SourceStep : Local → Local → Prop where
  | store {e xs b} (write : writes e = true) : SourceStep (.pending (e :: xs) b) (.pending xs true)
  | fence {xs b} : SourceStep (.pending (.fence :: xs) b) (.pending xs b)
  | pass : SourceStep (.pending [] true) .done
  | fail : SourceStep (.pending [] false) .trap

inductive SourceReachable (body : Body) : Local → Prop where
  | initial : SourceReachable body (.pending body false)
  | next {x y} (path : SourceReachable body x) (step : SourceStep x y) : SourceReachable body y

def invariant : Local → Prop
  | .pending xs b => b = true ∨ xs.any writes = true
  | .done => True
  | .trap => False

theorem source_safe {body x} (ok : body.any writes = true) (path : SourceReachable body x) :
    invariant x := by
  induction path with
  | initial => exact Or.inr ok
  | next _ step before =>
    cases step with
    | store => exact Or.inl rfl
    | fence => simpa [invariant, writes] using before
    | pass => trivial
    | fail => simp [invariant] at before

def related : Local → Nested.Thread → Prop
  | .pending xs b, t => t.held = [] ∧ t.stack = [] ∧ t.sent.contains 1 = b ∧
      t.code = Nested.straight (lower xs)
  | .done, t => t.held = [] ∧ t.stack = [] ∧ t.code = .ret
  | .trap, _ => False

def localStep (t : Nested.Thread) (d : Bool) :=
  Nested.step t (fun _ => true) (fun x => t.sent.contains x) d

-- Each source transition is simulated by a single step or an erased
-- receive fence. The false branch is unreachable, not a blocking wait.
theorem forward {x y t} (live : invariant x) (rel : related x t)
    (step : SourceStep x y) (d : Bool) :
    related y t ∨ ∃ u, localStep t d = some u ∧ related y u := by
  cases step with
  | fence => exact .inl rel
  | @store e xs b write =>
    obtain ⟨held, stack, _, code⟩ := rel
    cases e <;> simp [writes] at write
    all_goals
      right
      simp [localStep, code, Nested.step, Nested.straight, lower, related, held, stack]
  | pass =>
    obtain ⟨held, stack, sent, code⟩ := rel
    right
    simp at sent
    simp [localStep, code, Nested.step, Nested.straight, lower, related, held, stack, sent]
  | fail => simp [invariant] at live

-- Conversely one committed execution step consumes any preceding
-- private fences followed by exactly one source publication or read.
private theorem pending_step {body t d u} (xs : Body) (b : Bool)
    (path : SourceReachable body (.pending xs b)) (rel : related (.pending xs b) t)
    (ran : localStep t d = some u) :
    ∃ y, SourceReachable body y ∧ related y u := by
  induction xs with
  | nil =>
    obtain ⟨held, stack, sent, code⟩ := rel
    cases b <;> simp at sent <;> simp [localStep, code, lower, Nested.straight, Nested.step, sent] at ran
    subst u
    exact ⟨_, .next path .pass, held, stack, rfl⟩
  | cons e xs ih =>
    cases e with
    | fence => exact ih (.next path .fence) rel
    | direct | helper =>
      obtain ⟨held, stack, _, code⟩ := rel
      simp [localStep, code, lower, Nested.straight, Nested.step] at ran
      subst u
      exact ⟨_, .next path (.store rfl), held, stack, by simp, rfl⟩

theorem backward {body x t d u} (path : SourceReachable body x) (rel : related x t)
    (ran : localStep t d = some u) :
    ∃ y, SourceReachable body y ∧ related y u := by
  cases x with
  | pending xs b => exact pending_step xs b path rel ran
  | done =>
    obtain ⟨_, stack, code⟩ := rel
    simp [localStep, code, stack, Nested.step] at ran
  | trap => contradiction

#print axioms source_safe
#print axioms forward
#print axioms backward


theorem runtime_refines {body : Body} {s : Nested.State 1}
    (path : Nested.Reaches (V3.straight [lower body]).program s) :
    ∃ x, SourceReachable body x ∧ related x (s 0) := by
  induction path with
  | start => exact ⟨_, .initial, rfl, rfl, rfl, rfl⟩
  | @step s i t d _ ran ih =>
    have index : i = 0 := Subsingleton.elim _ _
    subst i
    obtain ⟨x, reach, rel⟩ := ih
    have ready : Nested.ready s = (fun x => (s 0).sent.contains x) := by
      funext x
      simp [Nested.ready, List.finRange]
    have empty : (s 0).held = [] ∧ (s 0).stack = [] := by
      cases x with
      | pending | done => exact ⟨rel.1, rel.2.1⟩
      | trap => contradiction
    have avail : Nested.free s = (fun _ => true) := by
      funext x
      simp [Nested.free, Nested.owned, Nested.suspended, empty.1, empty.2, List.finRange]
    rw [Nested.next?, ready, avail] at ran
    have step : localStep (s 0) d = some t := ran
    simpa [Nested.update] using backward reach rel step

#print axioms runtime_refines

end Omega.Synchronization.Compiler
