import RuntimeHeadBound

namespace Omega.Strengthening.Runtime.HeadSupport
open ArenaGrants StoredGraph HeadReduction HeadMachine

/-- Only raw primitive successes with both endpoints in the selected states need replay. -/
structure PrimitivesOn (states : List σ) (R : σ → τ → Prop) (rawOps : Operations σ) (localOps : Operations τ) : Prop where
  instantiateEmpty : ∀ {b s t k next}, s ∈ states → next ∈ states → R s t → rawOps.instantiateEmpty b s = (some k,next) →
    ∃ after, localOps.instantiateEmpty b t = (some k,after) ∧ R next after
  substitute : ∀ {b x s t k next}, s ∈ states → next ∈ states → R s t → rawOps.substitute b x s = some (k,next) →
    ∃ after, localOps.substitute b x t = some (k,after) ∧ R next after
  insertApply : ∀ {f x s t k next}, s ∈ states → next ∈ states → R s t → rawOps.insertApply f x s = some (k,next) →
    ∃ after, localOps.insertApply f x t = some (k,after) ∧ R next after

private def Related (states : List σ) (R : σ → τ → Prop) : Result σ → Result τ → Prop
  | .refused, _ => True
  | .next q budget s, raw => s ∈ states → ∃ t, raw = .next q budget t ∧ R s t
  | .returned k budget s, raw => s ∈ states → ∃ t, raw = .returned k budget t ∧ R s t

private def neutral (old h arg parent : Key) (tail : List Key) (budget : Nat) (ops : Operations σ) (s : σ) :=
  if old = h then routeResult .neutral [.replace] parent tail budget s else
    match ops.insertApply h arg s with
    | none => .refused
    | some (k,next) => routeResult .neutral [.replace] k tail budget next

private theorem step_related (p : PrimitivesOn states R rawOps localOps) (here : s ∈ states) (start : R s t)
    (read : Reader) (ds : List DeclarationEntry) (q : State) (budget : Nat) :
    Related states R (step read ds rawOps q budget s) (step read ds localOps q budget t) := by
  rcases q with ⟨phase,h,stack⟩
  cases phase with
  | descend =>
    simp only [step,descend]
    cases read h with
    | none => trivial
    | some row =>
      cases row <;> try exact fun _ => ⟨t,rfl,start⟩
      case constant i =>
        simp only
        cases ds[i]? with
        | none => trivial
        | some e =>
          simp only
          split
          · trivial
          · cases e.body with
            | none => exact fun _ => ⟨t,rfl,start⟩
            | some b =>
              cases budget with
              | zero => trivial
              | succ n =>
                simp only
                cases call : rawOps.instantiateEmpty b s with | mk result next =>
                  cases result with
                  | none => trivial
                  | some k =>
                    intro reached
                    obtain ⟨after,raw,rel⟩ := p.instantiateEmpty here reached start call
                    rw [raw]
                    exact ⟨after,rfl,rel⟩
  | unwind =>
    cases stack with
    | nil => exact fun _ => ⟨t,rfl,start⟩
    | cons parent tail =>
      simp only [step,unwind]
      cases read parent with
      | none => cases read h <;> trivial
      | some row =>
        cases row <;> try (cases read h <;> trivial)
        rename_i old arg
        cases read h with
        | none => trivial
        | some focus =>
          have neutral_ok : Related states R (neutral old h arg parent tail budget rawOps s)
              (neutral old h arg parent tail budget localOps t) := by
            dsimp only [neutral]
            split
            · exact fun _ => ⟨t,rfl,start⟩
            · cases call : rawOps.insertApply h arg s with
              | none => trivial
              | some pair =>
                obtain ⟨k,next⟩ := pair
                intro reached
                obtain ⟨after,raw,rel⟩ := p.insertApply here reached start call
                rw [raw]
                exact ⟨after,rfl,rel⟩
          cases focus with
          | lambda a b =>
            cases budget with
            | zero => trivial
            | succ n =>
              simp only
              cases call : rawOps.substitute b arg s with
              | none => trivial
              | some pair =>
                obtain ⟨k,next⟩ := pair
                intro reached
                obtain ⟨after,raw,rel⟩ := p.substitute here reached start call
                rw [raw]
                exact ⟨after,rfl,rel⟩
          | _ => exact neutral_ok

/-- States on the raw evaluation path, in order. Repeated states remain visible;
    no equality test is needed on the heap. A return contributes its final state. -/
def states (read : Reader) (ds : List DeclarationEntry) (ops : Operations σ) :
    Nat → State → Nat → σ → List σ
  | 0, _, _, s => [s]
  | fuel+1, q, budget, s =>
    s :: match step read ds ops q budget s with
      | .next q' left mid => states read ds ops fuel q' left mid
      | .returned _ _ last => [last]
      | .refused => []

private theorem starts {read : Reader} {ops : Operations σ} :
    s ∈ states read ds ops fuel q budget s := by cases fuel <;> simp [states]

private theorem ends {read : Reader} {ops : Operations σ} {s last : σ}
    (done : HeadMachine.evaluate read ds ops fuel q budget s = some (k,left,last)) :
    last ∈ states read ds ops fuel q budget s := by
  induction fuel generalizing q budget s with
  | zero => contradiction
  | succ fuel ih =>
    rw [HeadMachine.evaluate] at done
    cases act : step read ds ops q budget s with
    | refused => simp [act] at done
    | returned h b z =>
      rw [act] at done
      obtain ⟨rfl,rfl,rfl⟩ := Option.some.inj done
      simp [states,act]
    | next q' b z =>
      rw [act] at done
      simpa only [states,act] using List.mem_cons_of_mem s (ih done)

private theorem evaluate_covered {σ : Type u} {τ : Type v} {R : σ → τ → Prop} {support : List σ}
    {rawOps : Operations σ} {localOps : Operations τ} {s next : σ} {t : τ}
    {read : Reader} {ds : List DeclarationEntry} {fuel budget left : Nat} {q : State} {k : Key}
    (p : PrimitivesOn support R rawOps localOps) (start : R s t)
    (covered : ∀ z ∈ states read ds rawOps fuel q budget s, z ∈ support)
    (done : HeadMachine.evaluate read ds rawOps fuel q budget s = some (k,left,next)) :
    ∃ after, HeadMachine.evaluate read ds localOps fuel q budget t = some (k,left,after) ∧ R next after := by
  induction fuel generalizing q budget s t with
  | zero => contradiction
  | succ fuel ih =>
    have both := step_related p (covered s starts) start read ds q budget
    rw [HeadMachine.evaluate] at done ⊢
    cases act : step read ds rawOps q budget s with
    | refused => simp [act] at done
    | returned h b z =>
      rw [act] at done both
      obtain ⟨rfl,rfl,rfl⟩ := Option.some.inj done
      obtain ⟨after,replay,endRel⟩ := both (covered _ (by simp [states,act]))
      exact ⟨after,by rw [replay],endRel⟩
    | next q' remaining mid =>
      rw [act] at done both
      have tail : ∀ z ∈ states read ds rawOps fuel q' remaining mid, z ∈ support :=
        fun z mem => covered z (by simpa only [states,act] using List.mem_cons_of_mem s mem)
      obtain ⟨t',replay,rel⟩ := both (tail mid starts)
      rw [replay]
      exact ih rel tail done

theorem evaluate_on {σ : Type u} {τ : Type v} {R : σ → τ → Prop}
    {rawOps : Operations σ} {localOps : Operations τ} {s next : σ} {t : τ}
    {read : Reader} {ds : List DeclarationEntry} {fuel budget left : Nat} {q : State} {k : Key}
    (p : PrimitivesOn (states read ds rawOps fuel q budget s) R rawOps localOps)
    (start : R s t)
    (done : HeadMachine.evaluate read ds rawOps fuel q budget s = some (k,left,next)) :
    ∃ after, HeadMachine.evaluate read ds localOps fuel q budget t = some (k,left,after) ∧ R next after :=
  evaluate_covered p start (fun _ located => located) done

def finiteStates (ids : List Key) (read : Reader) (ds : List DeclarationEntry)
    (rawOps : Operations σ) (h : Key) (budget : Nat) (s : σ) : List σ :=
  let q : State := ⟨.descend,h,[]⟩
  states read ds rawOps (remainingWork ids q budget + 1) q budget s

variable {σ : Type u} {τ : Type v} {R : σ → τ → Prop} {rawOps : Operations σ}
  {localOps : Operations τ} {s next : σ} {t : τ}
  {read : Reader} {ds : List DeclarationEntry} {ids : List Key} {h k : Key} {budget left : Nat}

theorem finiteStates_start : s ∈ finiteStates ids read ds rawOps h budget s := starts

theorem finiteStates_end (done : HeadMachine.normalizeFinite ids read ds rawOps h budget s = some (k,left,next)) :
    next ∈ finiteStates ids read ds rawOps h budget s := ends done

theorem normalizeFinite_on (p : PrimitivesOn (finiteStates ids read ds rawOps h budget s) R rawOps localOps)
    (start : R s t) (done : HeadMachine.normalizeFinite ids read ds rawOps h budget s = some (k,left,next)) :
    ∃ after, HeadMachine.normalizeFinite ids read ds localOps h budget t = some (k,left,after) ∧ R next after :=
  evaluate_on p start done

theorem normalizeFinite_support (done : HeadMachine.normalizeFinite ids read ds rawOps h budget s = some (k,left,next)) :
    ∃ support : List σ, s ∈ support ∧ next ∈ support ∧ ∀ {t},
      PrimitivesOn support R rawOps localOps → R s t →
        ∃ after, HeadMachine.normalizeFinite ids read ds localOps h budget t = some (k,left,after) ∧ R next after :=
  ⟨_,finiteStates_start,finiteStates_end done,fun p r => normalizeFinite_on p r done⟩

#print axioms evaluate_on
#print axioms finiteStates_start
#print axioms finiteStates_end
#print axioms normalizeFinite_on
#print axioms normalizeFinite_support
end Omega.Strengthening.Runtime.HeadSupport
