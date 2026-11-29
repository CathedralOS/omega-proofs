import Interpretation

namespace Omega.Consistency
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative DependentRules Contextual

variable [w : World]

def Holds (ρ : Nat → Nat) (σ τ : VEnv n) : Claim n → Prop
  | .typing t T => At ρ (sub σ T) (sub τ T) (sub σ t) (sub τ t)
  | .conversion a b T => At ρ (sub σ T) (sub τ T) (sub σ a) (sub τ b)

private abbrev Valid (ρ : Nat → Nat) (Γ : Ctx n) (q : Claim n) :=
  ∀ {σ τ}, Envs ρ Γ σ τ → Holds ρ σ τ q

private theorem product (dom : Valid ρ Γ (.typing A (.univ ka i)))
    (cod : Valid ρ (.ext Γ A) (.typing B (.univ kb j))) :
    Valid ρ Γ (.typing (.pi A B) (.univ kb (.join i j))) := by
  classical
  intro σ τ env
  obtain ⟨d,domain⟩ := at_universe.mp (dom env)
  have per := (meaning_laws _ domain).relation
  let Bl := sub (upS σ) B
  let Br := sub (upS τ) B
  have paired (x y : Value) (h : d x y) : ∃ r, Meaning ρ (denote ρ j) kb (plug x Bl) (plug y Br) r := by
    have along := at_universe.mp (cod (.ext env ⟨_,_,_,domain,h⟩))
    simpa only [Bl,Br,Coherence.instantiate,Codes,push] using along
  let c (x : Value) := if h : d x x then Classical.choose (paired x x h) else Never
  have self (x : Value) (h : d x x) : Meaning ρ (denote ρ j) kb (plug x Bl) (plug x Br) (c x) := by
    simpa only [c,dite_eq_left h] using Classical.choose_spec (paired x x h)
  have fiber (x y : Value) (h : d x y) : Meaning ρ (denote ρ j) kb (plug x Bl) (plug y Br) (c x) := by
    obtain ⟨r,p⟩ := paired x y h
    rw [unique (self x (per.left h)) p (.beta .refl)]
    exact p
  have agree (x y : Value) (h : d x y) : c x = c y :=
    unique (meaning_laws _ (fiber x y h)).reverse (meaning_laws _ (self y (per.right h))).reverse (.beta .refl)
  apply at_universe.mpr
  exact ⟨_, pi_code (.beta .refl) (.beta .refl) (upward domain (Nat.le_max_left _ (denote ρ j)))
    (fun x y h => upward (fiber x y h) (Nat.le_max_right (denote ρ i) _)) agree⟩

omit w in
private theorem applied_lambda (σ : VEnv n) (A : Tm n) (t : Tm (n+1)) (x : Value) :
    Equal (.app (sub σ (.lam A t)) x) (sub (push σ x) t) := by
  rw [← Coherence.instantiate]
  exact .beta .contract

private theorem lambdaPair (dom : Valid ρ Γ (.typing A (.univ ka i)))
    (cod : Valid ρ (.ext Γ A) (.typing B (.univ kb j)))
    (body : ∀ {σ τ}, Envs ρ (.ext Γ A) σ τ → At ρ (sub σ B) (sub τ B) (sub σ t) (sub τ v))
    (env : Envs ρ Γ σ τ) :
    At ρ (sub σ (.pi A B)) (sub τ (.pi A B)) (sub σ (.lam A t)) (sub τ (.lam A v)) := by
  obtain ⟨r,types⟩ := at_universe.mp (product dom cod env)
  obtain ⟨_,d,c,rfl,domain,fibers,_⟩ := (pi_view types).parts
  refine ⟨_,_,_,types,?_⟩
  intro x y xy
  obtain ⟨_,_,_,code,terms⟩ := body (.ext env ⟨_,_,_,domain,xy⟩)
  have fiber := fibers x y xy
  rw [Coherence.instantiate,Coherence.instantiate] at fiber
  cases unique code fiber (.beta .refl)
  exact (meaning_laws _ code).relation.respects terms (applied_lambda σ A t x).symm (applied_lambda τ A v y).symm

omit w in
private theorem eta_result (σ : VEnv n) (A f : Tm n) (x : Value) :
    Equal (.app (sub σ (.lam A (FunctionEta.freshApp f))) x) (.app (sub σ f) x) := by
  have pop : sub (push σ x) (wk f) = sub σ f := by rw [wk,sub_ren]; rfl
  have top : push σ x 0 = x := rfl
  simpa only [FunctionEta.freshApp,sub,pop,top] using applied_lambda σ A (FunctionEta.freshApp f) x

private theorem etaPair (env : Envs ρ Γ σ τ) (p : Valid ρ Γ (.typing f (.pi A B))) :
    Holds ρ σ τ (.conversion f (.lam A (FunctionEta.freshApp f)) (.pi A B)) := by
  obtain ⟨n,k,r,types,fg⟩ := p env
  obtain ⟨_,d,c,rfl,_,fibers,_⟩ := (pi_view types).parts
  refine ⟨n,k,_,types,?_⟩
  intro x y xy
  exact (meaning_laws _ (fibers x y xy)).relation.respects (fg x y xy) (.beta .refl) (eta_result τ A f y).symm

private theorem strictPair (env : Envs ρ Γ σ τ) (formed : Valid ρ Γ (.typing P (.univ .strict l)))
    (a : Valid ρ Γ (.typing x P)) (b : Valid ρ Γ (.typing y P)) : Holds ρ σ τ (.conversion x y P) := by
  obtain ⟨r,code⟩ := at_universe.mp (formed env)
  obtain ⟨_,_,_,left,xx⟩ := a env.left
  obtain ⟨_,_,_,right,yy⟩ := b env.right
  cases unique left code (.beta .refl)
  cases unique right (meaning_laws _ code).reverse (.beta .refl)
  exact ⟨_,_,_,code,(meaning_laws _ code).strict rfl xx yy⟩

private theorem At.withTypes (h : At ρ L R x y) (types : At ρ L S a b) : At ρ L S x y := by
  obtain ⟨_,_,_,p,h⟩ := h
  obtain ⟨_,_,_,q,_⟩ := types
  cases unique p q (.beta .refl)
  exact ⟨_,_,_,q,h⟩

theorem fundamental {Γ : Ctx n} (p : Derivation u Γ q) (ρ : Nat → Nat)
    {σ τ : VEnv n} (e : Envs ρ Γ σ τ) : Holds ρ σ τ q := by
  induction p with
  | var i => exact e.get i
  | sort l => exact at_universe.mpr ⟨_,sort_code (.beta .refl) (.beta .refl) (Nat.lt_succ_self _)⟩
  | pi _ _ a b => exact product a b e
  | lam _ _ _ a b t => exact lambdaPair a b t e
  | app _ _ f a => simpa only [Holds,sub,sub_plug] using apply_at (f e) (a e)
  | coreConvert _ h _ a _ => exact (a e).ordinary (h.subst σ) (h.subst τ)
  | convert _ _ _ a eq t => exact (a e).convert (eq e) (t e)
  | coreEq _ _ h a _ => exact (a e).rewrite (.beta .refl) (h.subst τ)
  | strict _ _ _ p a b => exact strictPair e p a b
  | eta _ _ _ f _ _ => exact etaPair e f
  | lambdaEq _ _ _ a b t => exact lambdaPair a b t e
  | appEq _ _ _ _ f a t _ =>
    apply At.withTypes (types := t e)
    simpa only [Holds,sub,sub_plug] using apply_at (f e) (a e)
  | symm _ a => exact (a e.symm).symm
  | trans _ _ a b => exact (a e).chain (b e.right)
  | atType _ h _ a _ => exact (a e).ordinary (h.subst σ) (h.subst τ)
  | transportEq _ _ _ a eq t => exact (a e).convert (eq e) (t e)

end Omega.Consistency
