import Contextual
import ApplicationAgreement

namespace Omega.FormationTyping.Coherence
open Omega.Dependent Declarative Contextual

abbrev Native (u : Nat) (Δ : Ctx m) (Γ : Ctx n) (σ : Sub m n) :=
  ∀ i, Derives u Γ (σ i) (sub σ (Δ.get i))

-- Two substitutions may send a binding to different terms at different
-- written types. Each side is independently typed in the destination.
structure Environment (u : Nat) (Δ : Ctx m) (Γ : Ctx n) (σ τ : Sub m n) : Prop where
  left : Native u Δ Γ σ
  right : Native u Δ Γ τ
  terms : ∀ {t T}, Derives u Δ t T → Same u Γ (sub σ t) (sub τ t) (sub σ T)

def push (x : Tm n) (σ : Sub m n) : Sub (m+1) n := Fin.cases x σ

theorem instantiate (B : Tm (m+1)) (x : Tm n) (σ : Sub m n) :
    plug x (sub (upS σ) B) = sub (push x σ) B := by
  rw [plug,sub_sub]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => plug_wk x (σ j)) i

private theorem pop (t : Tm m) (x : Tm n) (σ : Sub m n) : sub (push x σ) (wk t) = sub σ t := by
  rw [wk,sub_ren]
  rfl

theorem native_push {Δ : Ctx m} {Γ : Ctx n} {σ : Sub m n} (env : Native u Δ Γ σ)
    (arg : Derives u Γ x (sub σ A)) : Native u (.ext Δ A) Γ (push x σ) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Derives u Γ x (sub (push x σ) (wk A))
    rwa [pop]
  · change Derives u Γ (σ j) (sub (push x σ) (wk (Δ.get j)))
    rw [pop]; exact env j

theorem identity (Γ : Ctx n) : Environment u Γ Γ Tm.var Tm.var := by
  have bindings : Native u Γ Γ Tm.var := fun i => by rw [sub_vars]; exact .var i
  refine ⟨bindings,bindings,fun t => ?_⟩
  simp only [sub_vars]
  exact .known (.core t t (.beta .refl))

private inductive Transfer (u : Nat) (Γ : Ctx n) : Tm n → Tm n → Prop where
  | same : Transfer u Γ T T
  | cast : Same u Γ S T (.univ k l) → Derives u Γ T (.univ k l) → Transfer u Γ S T

private theorem Transfer.term (e : Transfer u Γ S T) (old : Has u Γ t S) : Has u Γ t T := by
  cases e with
  | same => exact old
  | cast h formed => exact .convert old h formed

private theorem Transfer.equality (e : Transfer u Γ S T) (old : Same u Γ a b S) : Same u Γ a b T := by
  cases e with
  | same => exact old
  | cast h formed => exact .transportEq old h formed

-- Abstract the term over its binder. The previous environment relates both
-- instantiations of that lambda. Application congruence and the two typed
-- beta steps then relate the results with the actual arguments substituted.
private theorem body {Δ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (env : Environment u Δ Γ σ τ) (dom : Derives u Δ A (.univ kd i))
    (left : Derives u Γ x (sub σ A)) (right : Derives u Γ y (sub τ A))
    (args : Same u Γ x y (sub σ A)) (typed : Derives u (.ext Δ A) t T)
    (family : Derives u (.ext Δ A) T (.univ k l))
    (transfer : Transfer u Γ (sub (push y τ) T) (sub (push x σ) T)) :
    Same u Γ (sub (push x σ) t) (sub (push y τ) t) (sub (push x σ) T) := by
  have lambda := Derives.lam dom family typed
  have fnEq := env.terms lambda
  have lx := Derives.app (Declarative.substitute lambda σ Γ env.left) left
  have ry := Derives.app (Declarative.substitute lambda τ Γ env.right) right
  change Derives u Γ _ (plug x (sub (upS σ) T)) at lx
  change Derives u Γ _ (plug y (sub (upS τ) T)) at ry
  rw [instantiate] at lx ry
  have leftBody := Declarative.substitute typed _ Γ (native_push env.left left)
  have rightBody := Declarative.substitute typed _ Γ (native_push env.right right)
  have leftBeta : Equal (.app (sub σ (.lam A t)) x) (sub (push x σ) t) := by
    rw [← instantiate]; exact .beta .contract
  have rightBeta : Equal (.app (sub τ (.lam A t)) y) (sub (push y τ) t) := by
    rw [← instantiate]; exact .beta .contract
  have result := Judgment.app fnEq args
  have common : Same u Γ (.app (sub σ (.lam A t)) x) (.app (sub τ (.lam A t)) y) (sub (push x σ) T) := by
    rw [← instantiate] at lx ⊢
    apply result (.base lx)
    rw [instantiate]
    exact transfer.term (.base ry)
  exact .trans (.known (.core leftBody lx leftBeta.symm)) (.trans common
    (transfer.equality (.known (.core ry rightBody rightBeta))))

-- First transport the type of the result, which has a universe on both
-- sides. Then transport the term at that type. Neither step needs to check
-- the right argument at the left instantiated domain in the base calculus.
theorem extend {Δ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (formed : Formed u Δ) (env : Environment u Δ Γ σ τ) (dom : Derives u Δ A (.univ kd i))
    (left : Derives u Γ x (sub σ A)) (right : Derives u Γ y (sub τ A))
    (args : Same u Γ x y (sub σ A)) :
    Environment u (.ext Δ A) Γ (push x σ) (push y τ) := by
  refine ⟨native_push env.left left,native_push env.right right,?_⟩
  intro t T typed
  have extended := Formed.ext formed dom
  obtain ⟨_,_,family⟩ := regularity extended typed
  obtain ⟨_,_,sortOfFamily⟩ := regularity extended family
  have eqT := body env dom left right args family sortOfFamily .same
  have sort := Declarative.substitute family _ Γ (native_push env.left left)
  exact body env dom left right args typed family (.cast (.symm eqT) sort)

#print axioms instantiate
#print axioms identity
#print axioms native_push
#print axioms extend
end Omega.FormationTyping.Coherence
