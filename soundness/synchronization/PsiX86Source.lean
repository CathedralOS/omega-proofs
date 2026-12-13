import PsiClosure
import PsiX86Registers

namespace Omega.Synchronization.X64
open Omega.Synchronization.Psi

def snapshot (t : Psi.Thread) : V3.Snapshot := ⟨1, fun _ => Nested.embedThread t⟩

def follows (t u : Psi.Thread) : Prop :=
  Psi.next? (n := 1) (fun _ => t) 0 = some u

variable {env : V3.AdmittedEnvironment} {p : V3.ProductionArtifact}
variable {t u : Psi.Thread} {op : Op} {tail : List Op} {r : Regs}

theorem source_unique (path : V3.ProductionReachable env p (snapshot t)) : t.held.Nodup := by
  have unique := (V3.production_safe path).2.1.1 (0 : Fin 1)
  simpa [snapshot, Nested.owned, Nested.suspended, Nested.embedThread] using unique

-- A straight worker cannot observe IRQ delivery. Preserve the actual
-- admitted environment when lifting a source step.
theorem source_advance (path : V3.ProductionReachable env p (snapshot t)) (step : follows t u) :
    V3.ProductionReachable env p (snapshot u) := by
  have choice : ∃ d, V3.allowed env d := by
    cases env with
    | fixed b => exact ⟨b, rfl⟩
    | arbitrary => exact ⟨false, trivial⟩
  obtain ⟨d, allowed⟩ := choice
  have run := Nested.conservative_step (n := 1) (fun _ => t) 0 d
  unfold follows at step
  rw [step, Option.map_some] at run
  have moved := V3.ProductionReachable.advance path allowed run
  have same : Nested.update (n := 1) (fun _ => Nested.embedThread t) 0 (Nested.embedThread u)
      = fun _ => Nested.embedThread u := by
    funext i
    simp [Nested.update, show i = 0 from Subsingleton.elim _ _]
  rw [same] at moved
  exact moved

private theorem enabled (path : V3.ProductionReachable env p (snapshot t))
    (pending : Psi.finished t = false) : ∃ u, follows t u := by
  have blocked : Nested.finished (Nested.embedThread t) = false :=
    (Nested.conservative_finish t).trans pending
  obtain ⟨i, next, run⟩ := (V3.production_safe path).2.2.2 false ⟨(0 : Fin 1), blocked⟩
  have only : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
  rw [only] at run
  have eq := Nested.conservative_step (n := 1) (fun _ => t) 0 false
  have actual := eq.symm.trans run
  obtain ⟨u, step, _⟩ := Option.map_eq_some_iff.mp actual
  exact ⟨u, step⟩

theorem source_done (path : V3.ProductionReachable env p (snapshot t)) (code : t.code = []) :
    Psi.finished t = true := by
  cases done : Psi.finished t with
  | true => rfl
  | false =>
    obtain ⟨u, step⟩ := enabled path done
    simp [follows, Psi.next?, code] at step

private theorem agreement (unique : t.held.Nodup) (code : t.code = op :: tail)
    (same : view r = flags t) (lt : operand op < 32) :
    (Psi.next? (n := 1) (fun _ => t) 0).map flags =
      if ready r op then some (view (write r op)) else none := by
  rw [← bit_step r op lt, same]
  exact (flag_agreement (s := fun _ : Fin 1 => t) code unique).symm

-- Refusal reflection does not require a reachable or admitted input.
theorem source_blocked (unique : t.held.Nodup) (code : t.code = op :: tail)
    (same : view r = flags t) (lt : operand op < 32) :
    ready r op = false ↔ Psi.next? (n := 1) (fun _ => t) 0 = none := by
  have eq := agreement unique code same lt
  cases available : ready r op <;> cases ran : Psi.next? (n := 1) (fun _ => t) 0 <;>
    simp [available, ran] at eq ⊢

theorem source_step (path : V3.ProductionReachable env p (snapshot t)) (unique : t.held.Nodup)
    (code : t.code = op :: tail) (same : view r = flags t) (lt : operand op < 32) :
    ready r op = true ∧ ∃ u, follows t u ∧ V3.ProductionReachable env p (snapshot u) ∧
      u.held.Nodup ∧ u.code = tail ∧ view (write r op) = flags u := by
  obtain ⟨u, step⟩ := enabled path (by simp [Psi.finished, code])
  have nextPath := source_advance path step
  have eq := agreement unique code same lt
  unfold follows at step
  rw [step, Option.map_some] at eq
  split at eq <;> try contradiction
  refine ⟨by assumption, u, step, nextPath, source_unique nextPath, ?_, (Option.some.inj eq).symm⟩
  cases op <;> simp [Psi.next?, code] at step
  case publish => rw [← step]
  all_goals rw [← step.2]

#print axioms source_unique
#print axioms source_advance
#print axioms source_done
#print axioms source_blocked
#print axioms source_step
end Omega.Synchronization.X64
