import PsiAdmission

namespace Omega.Synchronization.Psi

-- The single-machine saved profile uses separate lock and signal tables.
-- Its wire tags are distinct from PSISYNC and the erased source markers.
structure Flags where
  held : Nat → Bool
  sent : Nat → Bool

def wireTag : Op → Nat
  | .acquire _ => 188
  | .release _ => 189
  | .publish _ => 190
  | .wait _ => 191

def permitted (tag : Nat) (held sent : Bool) : Bool :=
  match tag with
  | 188 => !held
  | 189 => held
  | 190 => true
  | 191 => sent
  | _ => false

def emptyFlags : Flags := ⟨fun _ => false, fun _ => false⟩

def flagStep (f : Flags) (op : Op) : Option Flags :=
  let x := operand op
  let tag := wireTag op
  if permitted tag (f.held x) (f.sent x) then
    some ⟨fun y => if x = y && (tag == 188 || tag == 189) then tag == 188 else f.held y,
          fun y => if x = y && tag == 190 then true else f.sent y⟩
  else none

def production (row : List Op) : Option Flags := do
  let f ← row.foldlM flagStep emptyFlags
  guard ((List.range 16).all fun x => !f.held x)
  return f

-- Duplicate publications collapse to a single latched signal. Exclusive
-- acquisition ensures that one release clears the corresponding lock bit.
def flags (t : Thread) : Flags := ⟨t.held.contains, t.sent.contains⟩

variable {s : State 1} {op : Op} {tail : List Op}

private theorem free_single (x : Nat) : free s x = !(s 0).held.contains x := by
  simp [free, List.finRange_succ]

private theorem ready_single (x : Nat) : ready s x = (s 0).sent.contains x := by
  simp [ready, List.finRange_succ]

theorem flag_agreement (code : (s 0).code = op :: tail) (unique : (s 0).held.Nodup) :
    flagStep (flags (s 0)) op = (next? s 0).map flags := by
  cases op <;>
    simp [flagStep, flags, operand, wireTag, permitted, next?, code, free_single, ready_single] <;>
    (try split) <;>
    simp_all [flags, funext_iff, unique.mem_erase_iff, eq_comm] <;>
    exact fun _ => rfl

private theorem consumes_one {t : Thread} (code : (s 0).code = op :: tail)
    (unique : (s 0).held.Nodup) (step : next? s 0 = some t) :
    t.code = tail ∧ t.held.Nodup := by
  cases op <;> simp [next?, code, free_single, ready_single] at step
  case acquire =>
    obtain ⟨absent, rfl⟩ := step
    simp [absent, unique]
  case release =>
    obtain ⟨_, rfl⟩ := step
    exact ⟨rfl, unique.erase _⟩
  case publish =>
    subst t
    exact ⟨rfl, unique⟩
  case wait =>
    obtain ⟨_, rfl⟩ := step
    exact ⟨rfl, unique⟩

private theorem enabled {row : List Op} {cert : Bytes}
    (h : admitted ⟨[row], cert⟩) (path : Reaches (program [row]) s)
    (pending : finished (s 0) = false) : ∃ t, next? s 0 = some t := by
  obtain ⟨i, t, step⟩ := progress (omega_deadlock_free _ h s path) ⟨0, pending⟩
  have only : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
  exact ⟨t, only ▸ step⟩

-- The invariant holds at every prefix, so there is no intermediate
-- refusal that a successful final return could conceal.
theorem production_refines {row : List Op} {cert : Bytes}
    (h : admitted ⟨[row], cert⟩) (front rest : List Op) (split : row = front ++ rest) :
    ∃ s : State 1, front.foldlM flagStep emptyFlags = some (flags (s 0)) ∧
      Reaches (program [row]) s ∧ (s 0).code = rest ∧ (s 0).held.Nodup := by
  have loop (xs : List Op) (s : State 1) (path : Reaches (program [row]) s)
      (unique : (s 0).held.Nodup) (code : (s 0).code = xs ++ rest) :
      ∃ u : State 1, xs.foldlM flagStep (flags (s 0)) = some (flags (u 0)) ∧
        Reaches (program [row]) u ∧ (u 0).code = rest ∧ (u 0).held.Nodup := by
    induction xs generalizing s with
    | nil => exact ⟨s, rfl, path, code, unique⟩
    | cons op xs ih =>
      rw [List.cons_append] at code
      obtain ⟨t, step⟩ := enabled h path (by simp [finished, code])
      obtain ⟨nextCode, nextUnique⟩ := consumes_one code unique step
      have run := ih (update s 0 t) (.step path step)
        (by simpa [update] using nextUnique) (by simpa [update] using nextCode)
      rw [List.foldlM_cons, flag_agreement code unique, step]
      simpa [update] using run
  exact loop front (initial (program [row])) .start (by constructor) split

theorem production_complete (row : List Op) (cert : Bytes) (h : admitted ⟨[row], cert⟩) :
    ∃ f, production row = some f ∧ ∀ x, f.held x = false := by
  obtain ⟨s, run, path, code, _⟩ := production_refines h row [] (by simp)
  have done : finished (s 0) = true := by
    cases halt : finished (s 0) with
    | true => rfl
    | false =>
      obtain ⟨t, step⟩ := enabled h path halt
      simp [next?, code] at step
  have clear : (s 0).held = [] := by simpa [finished, code] using done
  have allClear (x : Nat) : (flags (s 0)).held x = false := by simp [flags, clear]
  exact ⟨flags (s 0), by simp [production, run, allClear, guard], allClear⟩

#print axioms flag_agreement
#print axioms production_refines
#print axioms production_complete
end Omega.Synchronization.Psi
