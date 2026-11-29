import UniverseModel

namespace Omega.Consistency
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative DependentRules

abbrev VEnv (n : Nat) := Sub n 1
abbrev push (σ : VEnv n) (x : Value) : VEnv (n+1) := Coherence.push x σ

variable [w : World]

def At (ρ : Nat → Nat) (L R x y : Value) : Prop :=
  ∃ n k r, Meaning ρ n k L R r ∧ r x y

theorem At.symm (h : At ρ L R x y) : At ρ R L y x := by
  obtain ⟨n,k,r,types,xy⟩ := h
  have well := meaning_laws n types
  exact ⟨n,k,r,well.reverse,well.relation.flip xy⟩

theorem At.left (h : At ρ L R x y) : At ρ L L x x := by
  obtain ⟨n,k,r,types,xy⟩ := h
  have well := meaning_laws n types
  exact ⟨n,k,r,well.comp well.reverse (.beta .refl),well.relation.left xy⟩

inductive Envs (ρ : Nat → Nat) : {n : Nat} → Ctx n → VEnv n → VEnv n → Prop where
  | empty : Envs ρ .empty σ τ
  | ext : Envs ρ Γ σ τ → At ρ (sub σ A) (sub τ A) x y → Envs ρ (.ext Γ A) (push σ x) (push τ y)

theorem Envs.symm (h : Envs ρ Γ σ τ) : Envs ρ Γ τ σ := by
  induction h with
  | empty => exact .empty
  | ext _ pair ih => exact .ext ih pair.symm

theorem Envs.left (h : Envs ρ Γ σ τ) : Envs ρ Γ σ σ := by
  induction h with
  | empty => exact .empty
  | ext _ pair ih => exact .ext ih pair.left

theorem Envs.right (h : Envs ρ Γ σ τ) : Envs ρ Γ τ τ := h.symm.left

omit w in
private theorem pop (σ : VEnv n) (x : Value) (a : Tm n) : sub (push σ x) (wk a) = sub σ a := by
  rw [wk,sub_ren]; rfl

theorem Envs.get {Γ : Ctx n} (h : Envs ρ Γ σ τ) (i : Fin n) :
    At ρ (sub σ (Γ.get i)) (sub τ (Γ.get i)) (σ i) (τ i) := by
  induction h with
  | empty => exact Fin.elim0 i
  | @ext _ Γ σ τ A x y _ pair ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change At ρ (sub (push σ x) (wk A)) (sub (push τ y) (wk A)) x y
      rwa [pop,pop]
    · change At ρ (sub (push σ x) (wk (Γ.get j))) (sub (push τ y) (wk (Γ.get j))) (σ j) (τ j)
      simpa only [pop] using ih j

theorem at_universe : At ρ (.univ k l) (.univ k l) x y ↔ Codes (Meaning ρ (denote ρ l) k) x y := by
  let rank := denote ρ l + 1
  have code : Meaning ρ rank .relevant (.univ k l) (.univ k l) (Codes (Meaning ρ (denote ρ l) k)) :=
    sort_code (.beta .refl) (.beta .refl) (Nat.lt_succ_self _)
  constructor
  · rintro ⟨_,_,r,p,xy⟩
    cases unique p code (.beta .refl)
    exact xy
  · intro h; exact ⟨_,_,_,code,h⟩

theorem At.ordinary (h : At ρ L R x y) (a : Equal L L') (b : Equal R R') : At ρ L' R' x y := by
  obtain ⟨n,k,r,types,xy⟩ := h
  exact ⟨n,k,r,replace_code types a b,xy⟩

theorem At.rewrite (h : At ρ L R x y) (a : Equal x x') (b : Equal y y') : At ρ L R x' y' := by
  obtain ⟨n,k,r,types,xy⟩ := h
  exact ⟨n,k,r,types,(meaning_laws n types).relation.respects xy a b⟩

theorem At.chain (xy : At ρ L R x y) (yz : At ρ R R y z) : At ρ L R x z := by
  obtain ⟨n,k,r,types,h⟩ := xy
  obtain ⟨_,_,s,target,j⟩ := yz
  obtain rfl := unique (meaning_laws n types).reverse target (.beta .refl)
  exact ⟨n,k,r,types,(meaning_laws n types).relation.chain h j⟩

-- The type-equality premise is interpreted in the paired environment.
-- Regularity of the requested target supplies its two instances as well.
theorem At.convert (h : At ρ L R x y) (eq : At ρ (.univ k l) (.univ k l) L R')
    (target : At ρ (.univ k l) (.univ k l) L' R') : At ρ L' R' x y := by
  obtain ⟨_,_,r,old,xy⟩ := h
  obtain ⟨s,between⟩ := at_universe.mp eq
  obtain ⟨t,new⟩ := at_universe.mp target
  cases unique old between (.beta .refl)
  cases unique (meaning_laws _ between).reverse (meaning_laws _ new).reverse (.beta .refl)
  exact ⟨_,_,_,new,xy⟩

structure PiView (ρ : Nat → Nat) (n : Nat) (k : Kind) (A C : Value) (B D : Tm 2) (r : Rel) : Prop where
  parts : ∃ ka d c, r = Arrow d c ∧ Meaning ρ n ka A C d ∧
    (∀ x y, d x y → Meaning ρ n k (plug x B) (plug y D) (c x)) ∧ (∀ x y, d x y → c x = c y)

theorem pi_view (p : Meaning ρ n k (.pi A B) (.pi C D) r) : PiView ρ n k A C B D r := by
  rw [unfold_meaning] at p
  cases p with
  | atom _ h _ => exact False.elim (w.noPi h)
  | univ h _ _ => exact False.elim (no_sort_pi h.symm)
  | sigma _ h _ _ _ _ => exact False.elim (PairTerms.sum_not_pi h.symm)
  | pi left right dom fiber coherent =>
    obtain ⟨a,b⟩ := PiEquality.pi_injective left
    obtain ⟨c,d⟩ := PiEquality.pi_injective right
    rw [← unfold_meaning] at dom
    refine ⟨_,_,_,rfl,replace_code dom a.symm c.symm,fun x y xy => ?_,coherent⟩
    have f := fiber x y xy
    rw [← unfold_meaning] at f
    exact replace_code f (b.symm.subst (one x)) (d.symm.subst (one y))

theorem apply_at (fn : At ρ (.pi A B) (.pi C D) f g) (arg : At ρ A C x y) :
    At ρ (plug x B) (plug y D) (.app f x) (.app g y) := by
  obtain ⟨n,k,r,types,fg⟩ := fn
  obtain ⟨_,d,c,rfl,domain,fibers,_⟩ := (pi_view types).parts
  obtain ⟨_,_,_,a,xy⟩ := arg
  cases unique domain a (.beta .refl)
  exact ⟨_,_,_,fibers x y xy,fg x y xy⟩

end Omega.Consistency
