import PairSyntax

namespace Omega.DependentPairs
open Omega.Dependent Omega.Consistency Omega.FormationTyping Declarative
open Omega.FormationLevels

-- A typing is equality with the same term on each side. Conversion may
-- relate distinct terms, including when a later field's type depends on the first.
inductive Derives (u : Nat) : {n : Nat} → Context n → Term n → Term n → Term n → Prop where
  | var (i : Fin n) : Derives u Γ (.var i) (.var i) (Γ.get i)
  | sort : l.Scoped u → Derives u Γ (.univ k l) (.univ k l) (.univ .relevant (.next l))
  | pi : Derives u Γ A A (.univ ka i) → Derives u (.ext Γ A) B B (.univ kb j) →
      Derives u Γ (.pi A B) (.pi A B) (.univ kb (.join i j))
  | lam : Derives u Γ A A (.univ ka i) → Derives u (.ext Γ A) B B (.univ kb j) →
      Derives u (.ext Γ A) t v B → Derives u Γ (.lam A t) (.lam A v) (.pi A B)
  | app : Derives u Γ f g (.pi A B) → Derives u Γ a b A →
      Derives u Γ (.app f a) (.app g b) (B.atArg a)
  | ordinary : Derives u Γ a a T → Derives u Γ b b T → Ordinary a b → Derives u Γ a b T
  | coreConvert : Derives u Γ a b S → Ordinary S T → Derives u Γ T T (.univ k l) → Derives u Γ a b T
  | convert : Derives u Γ a b S → Derives u Γ S T (.univ k l) → Derives u Γ T T (.univ k l) → Derives u Γ a b T
  | strict : Derives u Γ T T (.univ .strict l) → Derives u Γ a a T → Derives u Γ b b T → Derives u Γ a b T
  | eta : Derives u Γ f f (.pi A B) → Derives u Γ f (.lam A (.app f.weaken (.var 0))) (.pi A B)
  | symm : Derives u Γ a b T → Derives u Γ b a T
  | trans : Derives u Γ a b T → Derives u Γ b c T → Derives u Γ a c T
  | sigma : Derives u Γ A A (.univ ka i) → Derives u (.ext Γ A) B B (.univ kb j) →
      Derives u Γ (.sigma A B) (.sigma A B) (.univ (sumKind ka kb) (.join i j))
  | sigmaEq : Derives u Γ A A (.univ ka i) → Derives u Γ A C (.univ ka i) →
      Derives u (.ext Γ A) B D (.univ kb j) →
      Derives u Γ (.sigma A B) (.sigma C D) (.univ (sumKind ka kb) (.join i j))
  | pair : Derives u Γ (.sigma A B) (.sigma A B) (.univ k l) → Derives u Γ x y A →
      Derives u Γ t v (B.atArg x) → Derives u Γ (.pair x t) (.pair y v) (.sigma A B)
  | fst : Derives u Γ p q (.sigma A B) → Derives u Γ (.fst p) (.fst q) A
  | snd : Derives u Γ p q (.sigma A B) → Derives u Γ (.snd p) (.snd q) (B.atArg (.fst p))
  | pairEta : Derives u Γ p p (.sigma A B) → Derives u Γ p (.pair (.fst p) (.snd p)) (.sigma A B)

section
variable [w : World]
abbrev Valid (ρ : Nat → Nat) (Γ : Context n) (x y T : Term n) := ∀ {σ τ}, Envs ρ Γ.model σ τ →
  At ρ (sub σ T.model) (sub τ T.model) (sub σ x.model) (sub τ y.model)



theorem lhs {Γ : Context n} (p : Valid ρ Γ a b T) : Valid ρ Γ a a T :=
  fun {_ _} e => (p e).chain (p e.right).symm

theorem withCode (h : At ρ L R x y) (code : Meaning ρ n k L S r) : At ρ L S x y := by
  obtain ⟨_,_,_,old,member⟩ := h
  cases unique old code (.beta .refl)
  exact ⟨_,_,_,code,member⟩

theorem fundamental {Γ : Context n} (d : Derives u Γ a b T) (ρ : Nat → Nat) : Valid ρ Γ a b T := by
  intro σ τ e
  induction d with
  | var i => simpa only [Term.model,Context.model_get,sub] using e.get i
  | sort => exact at_universe.mpr ⟨_,sort_code (.beta .refl) (.beta .refl) (Nat.lt_succ_self _)⟩
  | pi _ _ a b => exact product (a e) (fun xy => b (.ext e xy))
  | sigma _ _ a b => exact Pairs.formation (a e) (fun xy => b (.ext e xy))
  | lam _ _ _ a b t => exact lambdaPair (a e) (fun xy => b (.ext e xy)) (fun xy => t (.ext e xy))
  | app _ _ f a =>
    simp only [Term.model_atArg,Term.model,sub,sub_plug]
    exact (apply_at (f e) (a e)).withTypes (apply_at (lhs @f e) (lhs @a e))
  | ordinary _ _ eq a _ => exact (a e).rewrite (.beta .refl) (eq.model.subst τ)
  | coreConvert _ eq _ a _ => exact (a e).ordinary (eq.model.subst σ) (eq.model.subst τ)
  | convert _ _ _ a eq t => exact (a e).convert (eq e) (t e)
  | strict _ _ _ form a b => exact strictPair (form e) (a e.left) (b e.right)
  | eta _ f =>
    simpa only [Term.model,Term.weaken,Term.model_rename,FunctionEta.freshApp,Holds,wk] using etaPair (f e)
  | symm _ a => exact (a e.symm).symm
  | trans _ _ a b => exact (a e).chain (b e.right)
  | @sigmaEq _ _ A ka i C B D kb j _ _ _ left domain body =>
    have dom := domain e
    have own := left e
    obtain ⟨r,code⟩ := at_universe.mp own
    have cross {x y : Value} (xy : At ρ (sub σ A.model) (sub τ C.model) x y) :
        At ρ (.univ kb j) (.univ kb j) (plug x (sub (upS σ) B.model)) (plug y (sub (upS τ) D.model)) := by
      have ext := body (Envs.ext (A := A.model) e (withCode xy code))
      simpa only [Coherence.instantiate,Term.model,sub] using ext
    obtain ⟨_,_,types,fam,coh⟩ := relatedFamily dom (@cross)
    exact at_universe.mpr ⟨_,sigma_code rfl (.beta .refl) (.beta .refl) types fam coh⟩
  | pair _ _ _ form index rest =>
    obtain ⟨r,code⟩ := at_universe.mp (form e)
    obtain ⟨_,_,_,_,_,_,domain,fiber,_⟩ := Pairs.view code
    obtain ⟨_,_,_,native,xy⟩ := index e
    cases unique native domain (.beta .refl)
    have second := rest e
    simp only [Term.model_atArg,sub_plug] at second
    simpa only [Term.model,PairTerms.pair_sub,PairTerms.sum_sub] using
      Pairs.components code (index e) (withCode second (fiber _ _ xy))
  | fst _ p => exact (Pairs.projections (p e)).1
  | snd _ p =>
    simp only [Term.model_atArg,Term.model,sub_plug,PairTerms.field_sub]
    exact (Pairs.projections (p e)).2.withTypes (Pairs.projections (lhs @p e)).2
  | pairEta _ p =>
    simpa only [Term.model,PairTerms.sum_sub,PairTerms.pair_sub,PairTerms.field_sub] using Pairs.eta (p e)

end

def bottom (l : Level) : Term 0 := .pi (.univ .strict l) (.var 0)

theorem no_closed_witness (t : Term 0) : ¬ Derives u .empty t t (bottom l) := by
  intro h
  let ρ := fun _ : Nat => 0
  let σ : VEnv 0 := Fin.elim0
  have fn := fundamental h ρ (Envs.empty (σ := σ) (τ := σ))
  exact empty_elimination (apply_at fn (empty_element ρ l))

#print axioms fundamental
#print axioms no_closed_witness
end Omega.DependentPairs
