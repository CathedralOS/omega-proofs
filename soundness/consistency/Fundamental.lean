import Interpretation

namespace Omega.Consistency
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative DependentRules Contextual

variable [w : World]

def Holds (ρ : Nat → Nat) (σ τ : VEnv n) : Claim n → Prop
  | .typing t T => At ρ (sub σ T) (sub τ T) (sub σ t) (sub τ t)
  | .conversion a b T => At ρ (sub σ T) (sub τ T) (sub σ a) (sub τ b)

abbrev Under (ρ : Nat → Nat) (σ τ : VEnv n) (A : Tm n) (q : Claim (n+1)) :=
  ∀ {x y}, At ρ (sub σ A) (sub τ A) x y → Holds ρ (push σ x) (push τ y) q

-- Both binders interpret their domain once and their body at each pair
-- of related arguments. Families at related indices decode identically.
theorem relatedFamily (dom : At ρ (.univ ka i) (.univ ka i) A C)
    (cod : ∀ {x y}, At ρ A C x y → At ρ (.univ kb j) (.univ kb j) (plug x B) (plug y D)) :
    ∃ (d : Rel) (c : Value → Rel), Meaning ρ (denote ρ (.join i j)) ka A C d ∧
      (∀ x y, d x y → Meaning ρ (denote ρ (.join i j)) kb (plug x B) (plug y D) (c x)) ∧
      (∀ x y, d x y → c x = c y) := by
  classical
  obtain ⟨d,domain⟩ := at_universe.mp dom
  have per := (meaning_laws _ domain).relation
  have paired (x y : Value) (h : d x y) : ∃ r, Meaning ρ (denote ρ j) kb (plug x B) (plug y D) r := by
    exact at_universe.mp (cod ⟨_,_,_,domain,h⟩)
  let c (x : Value) := if h : d x x then Classical.choose (paired x x h) else Never
  have self (x : Value) (h : d x x) : Meaning ρ (denote ρ j) kb (plug x B) (plug x D) (c x) := by
    simpa only [c,dite_eq_left h] using Classical.choose_spec (paired x x h)
  have fiber (x y : Value) (h : d x y) : Meaning ρ (denote ρ j) kb (plug x B) (plug y D) (c x) := by
    obtain ⟨r,p⟩ := paired x y h
    rw [unique (self x (per.left h)) p (.beta .refl)]
    exact p
  have agree (x y : Value) (h : d x y) : c x = c y :=
    unique (meaning_laws _ (fiber x y h)).reverse (meaning_laws _ (self y (per.right h))).reverse (.beta .refl)
  exact ⟨d,c,upward domain (Nat.le_max_left _ (denote ρ j)),
    fun x y h => upward (fiber x y h) (Nat.le_max_right (denote ρ i) _),agree⟩

theorem dependentFamily (dom : Holds ρ σ τ (.typing A (.univ ka i)))
    (cod : Under ρ σ τ A (.typing B (.univ kb j))) :
    ∃ (d : Rel) (c : Value → Rel), Meaning ρ (denote ρ (.join i j)) ka (sub σ A) (sub τ A) d ∧
      (∀ x y, d x y → Meaning ρ (denote ρ (.join i j)) kb (plug x (sub (upS σ) B)) (plug y (sub (upS τ) B)) (c x)) ∧
      (∀ x y, d x y → c x = c y) := by
  apply relatedFamily dom
  intro x y xy
  simpa only [Holds,sub,push,Coherence.instantiate] using cod xy

theorem product (dom : Holds ρ σ τ (.typing A (.univ ka i)))
    (cod : Under ρ σ τ A (.typing B (.univ kb j))) :
    Holds ρ σ τ (.typing (.pi A B) (.univ kb (.join i j))) := by
  obtain ⟨d,c,domain,fiber,agree⟩ := dependentFamily dom cod
  exact at_universe.mpr ⟨_,pi_code (.beta .refl) (.beta .refl) domain fiber agree⟩

omit w in
private theorem applied_lambda (σ : VEnv n) (A : Tm n) (t : Tm (n+1)) (x : Value) :
    Equal (.app (sub σ (.lam A t)) x) (sub (push σ x) t) := by
  rw [← Coherence.instantiate]
  exact .beta .contract

theorem lambdaPair (dom : Holds ρ σ τ (.typing A (.univ ka i)))
    (cod : Under ρ σ τ A (.typing B (.univ kb j)))
    (body : Under ρ σ τ A (.conversion t v B)) :
    At ρ (sub σ (.pi A B)) (sub τ (.pi A B)) (sub σ (.lam A t)) (sub τ (.lam A v)) := by
  obtain ⟨r,types⟩ := at_universe.mp (product dom cod)
  obtain ⟨_,d,c,rfl,domain,fibers,_⟩ := (pi_view types).parts
  refine ⟨_,_,_,types,?_⟩
  intro x y xy
  obtain ⟨_,_,_,code,terms⟩ := body ⟨_,_,_,domain,xy⟩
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

theorem etaPair (p : Holds ρ σ τ (.typing f (.pi A B))) :
    Holds ρ σ τ (.conversion f (.lam A (FunctionEta.freshApp f)) (.pi A B)) := by
  obtain ⟨n,k,r,types,fg⟩ := p
  obtain ⟨_,d,c,rfl,_,fibers,_⟩ := (pi_view types).parts
  refine ⟨n,k,_,types,?_⟩
  intro x y xy
  exact (meaning_laws _ (fibers x y xy)).relation.respects (fg x y xy) (.beta .refl) (eta_result τ A f y).symm

theorem strictPair (formed : Holds ρ σ τ (.typing P (.univ .strict l)))
    (a : Holds ρ σ σ (.typing x P)) (b : Holds ρ τ τ (.typing y P)) : Holds ρ σ τ (.conversion x y P) := by
  obtain ⟨r,code⟩ := at_universe.mp formed
  obtain ⟨_,_,_,left,xx⟩ := a
  obtain ⟨_,_,_,right,yy⟩ := b
  cases unique left code (.beta .refl)
  cases unique right (meaning_laws _ code).reverse (.beta .refl)
  exact ⟨_,_,_,code,(meaning_laws _ code).strict rfl xx yy⟩

theorem At.withTypes (h : At ρ L R x y) (types : At ρ L S a b) : At ρ L S x y := by
  obtain ⟨_,_,_,p,h⟩ := h
  obtain ⟨_,_,_,q,_⟩ := types
  cases unique p q (.beta .refl)
  exact ⟨_,_,_,q,h⟩

theorem fundamental {Γ : Ctx n} (p : Derivation u Γ q) (ρ : Nat → Nat)
    {σ τ : VEnv n} (e : Envs ρ Γ σ τ) : Holds ρ σ τ q := by
  induction p with
  | var i => exact e.get i
  | sort l => exact at_universe.mpr ⟨_,sort_code (.beta .refl) (.beta .refl) (Nat.lt_succ_self _)⟩
  | pi _ _ a b => exact product (a e) (fun xy => b (.ext e xy))
  | lam _ _ _ a b t => exact lambdaPair (a e) (fun xy => b (.ext e xy)) (fun xy => t (.ext e xy))
  | app _ _ f a => simpa only [Holds,sub,sub_plug] using apply_at (f e) (a e)
  | coreConvert _ h _ a _ => exact (a e).ordinary (h.subst σ) (h.subst τ)
  | convert _ _ _ a eq t => exact (a e).convert (eq e) (t e)
  | coreEq _ _ h a _ => exact (a e).rewrite (.beta .refl) (h.subst τ)
  | strict _ _ _ p a b => exact strictPair (p e) (a e.left) (b e.right)
  | eta _ _ _ f _ _ => exact etaPair (f e)
  | lambdaEq _ _ _ a b t => exact lambdaPair (a e) (fun xy => b (.ext e xy)) (fun xy => t (.ext e xy))
  | appEq _ _ _ _ f a t _ =>
    apply At.withTypes (types := t e)
    simpa only [Holds,sub,sub_plug] using apply_at (f e) (a e)
  | symm _ a => exact (a e.symm).symm
  | trans _ _ a b => exact (a e).chain (b e.right)
  | atType _ h _ a _ => exact (a e).ordinary (h.subst σ) (h.subst τ)
  | transportEq _ _ _ a eq t => exact (a e).convert (eq e) (t e)

end Omega.Consistency
