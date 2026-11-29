import HeadSupport

namespace Omega.Strengthening.Runtime.HeadProjection
open ArenaGrants StoredGraph HeadReduction HeadMachine

/-- A successful primitive preserves physical handles and relates both successor states. -/
structure Primitives (R : σ → τ → Prop) (localOps : Operations σ) (rawOps : Operations τ) : Prop where
  instantiateEmpty : ∀ {b s t k next}, R s t → localOps.instantiateEmpty b s = (some k,next) →
    ∃ after, rawOps.instantiateEmpty b t = (some k,after) ∧ R next after
  substitute : ∀ {b x s t k next}, R s t → localOps.substitute b x s = some (k,next) →
    ∃ after, rawOps.substitute b x t = some (k,after) ∧ R next after
  insertApply : ∀ {f x s t k next}, R s t → localOps.insertApply f x s = some (k,next) →
    ∃ after, rawOps.insertApply f x t = some (k,after) ∧ R next after

private theorem Primitives.on {σ : Type u} {τ : Type v} {R : σ → τ → Prop}
    {localOps : Operations σ} {rawOps : Operations τ} (p : Primitives R localOps rawOps) (states : List σ) :
    HeadSupport.PrimitivesOn states R localOps rawOps where
  instantiateEmpty := fun _ _ rel call => p.instantiateEmpty rel call
  substitute := fun _ _ rel call => p.substitute rel call
  insertApply := fun _ _ rel call => p.insertApply rel call

/-- Every successful evaluation from related states preserves the exact focus,
    pending spine, reduction budget, and returned handle at each transition. -/
theorem evaluate {σ : Type u} {τ : Type v} {R : σ → τ → Prop}
    {localOps : Operations σ} {rawOps : Operations τ} {s next : σ} {t : τ}
    {read : Reader} {ds : List DeclarationEntry} {fuel budget left : Nat} {q : State} {k : Key}
    (p : Primitives R localOps rawOps) (start : R s t)
    (done : HeadMachine.evaluate read ds localOps fuel q budget s = some (k,left,next)) :
    ∃ after, HeadMachine.evaluate read ds rawOps fuel q budget t = some (k,left,after) ∧ R next after :=
  HeadSupport.evaluate_on (p.on _) start done

theorem normalizeFinite {σ : Type u} {τ : Type v} {R : σ → τ → Prop}
    {localOps : Operations σ} {rawOps : Operations τ} {s next : σ} {t : τ}
    {read : Reader} {ds : List DeclarationEntry} {ids : List Key} {h k : Key} {budget left : Nat}
    (p : Primitives R localOps rawOps) (start : R s t)
    (done : HeadMachine.normalizeFinite ids read ds localOps h budget s = some (k,left,next)) :
    ∃ after, HeadMachine.normalizeFinite ids read ds rawOps h budget t = some (k,left,after) ∧ R next after :=
  HeadSupport.normalizeFinite_on (p.on _) start done

#print axioms evaluate
#print axioms normalizeFinite
end Omega.Strengthening.Runtime.HeadProjection
