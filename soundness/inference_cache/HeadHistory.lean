import RuntimeHeadBound

namespace Omega.Strengthening.Runtime.HeadMachine
open ArenaGrants StoredGraph HeadReduction

/-- The three operations that can change the shared state during successful
    head normalization. The callbacks may allocate fresh handles. -/
structure History (G : σ → Prop) (ops : Operations σ) : Prop where
  instantiateEmpty : ∀ {b s h next}, G s → ops.instantiateEmpty b s = (some h,next) → G next
  substitute : ∀ {b x s h next}, G s → ops.substitute b x s = some (h,next) → G next
  insertApply : ∀ {f x s h next}, G s → ops.insertApply f x s = some (h,next) → G next

private def Carries (G : σ → Prop) : Result σ → Prop
  | .returned _ _ s | .next _ _ s => G s
  | .refused => True

variable {ops : Operations σ} {G : σ → Prop} {read : Reader} {ds : List DeclarationEntry}

private theorem step_carries (effects : History G ops) (initial : G s) (q : State) (budget : Nat) :
    Carries G (step read ds ops q budget s) := by
  rcases q with ⟨phase,h,stack⟩
  cases phase with
  | descend =>
    simp only [step,descend]
    cases read h with
    | none => trivial
    | some row =>
      cases row <;> try exact initial
      case constant i =>
        simp only
        cases ds[i]? with
        | none => trivial
        | some e =>
          simp only
          split
          · trivial
          · cases e.body with
            | none => exact initial
            | some body =>
              cases budget with
              | zero => trivial
              | succ n =>
                simp only
                cases call : ops.instantiateEmpty body s with | mk result next =>
                  cases result with
                  | none => trivial
                  | some out => exact effects.instantiateEmpty initial call
  | unwind =>
    cases stack with
    | nil => exact initial
    | cons p tail =>
      simp only [step,unwind]
      cases read p with
      | none => cases read h <;> trivial
      | some parent =>
        cases parent <;> try (cases read h <;> trivial)
        rename_i old arg
        cases read h with
        | none => trivial
        | some row =>
          have neutral : Carries G
              (if old = h then routeResult .neutral [.replace] p tail budget s else
                match ops.insertApply h arg s with
                | none => .refused
                | some (out,next) => routeResult .neutral [.replace] out tail budget next) := by
            split
            · exact initial
            · cases call : ops.insertApply h arg s with
              | none => trivial
              | some result => exact effects.insertApply initial call
          cases row with
          | lambda dom body =>
            cases budget with
            | zero => trivial
            | succ n =>
              simp only
              cases call : ops.substitute body arg s with
              | none => trivial
              | some result => exact effects.substitute initial call
          | _ => exact neutral

/-- A finite evaluation may start inside a pending application spine. Every
    continuing step supplies the invariant to the next iteration. -/
theorem evaluate_preserves (effects : History G ops) (initial : G s)
    (ok : evaluate read ds ops fuel q budget s = some (head,left,last)) : G last := by
  induction fuel generalizing q budget s with
  | zero => contradiction
  | succ n ih =>
    have carry := step_carries (read:=read) (ds:=ds) effects initial q budget
    rw [evaluate] at ok
    cases run : step read ds ops q budget s with
    | refused => simp [run] at ok
    | returned h b next =>
      rw [run] at carry ok
      obtain ⟨rfl,rfl,rfl⟩ := Option.some.inj ok
      exact carry
    | next q' b next =>
      rw [run] at carry ok
      exact ih carry ok

theorem normalizeFinite_preserves (effects : History G ops) (initial : G s)
    (ok : normalizeFinite ids read ds ops h budget s = some (head,left,last)) : G last :=
  evaluate_preserves effects initial ok

#print axioms evaluate_preserves
#print axioms normalizeFinite_preserves
end Omega.Strengthening.Runtime.HeadMachine
