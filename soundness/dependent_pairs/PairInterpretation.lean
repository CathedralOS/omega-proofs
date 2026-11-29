import Consistency

namespace Omega.Consistency.Pairs
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative PiEquality PairTerms
variable [w : World]

theorem formation (dom : Holds ρ σ τ (.typing A (.univ ka i)))
    (cod : Under ρ σ τ A (.typing B (.univ kb j))) :
    Holds ρ σ τ (.typing (sum A B) (.univ (sumKind ka kb) (.join i j))) := by
  obtain ⟨d,c,domain,fam,agree⟩ := dependentFamily dom cod
  exact at_universe.mpr ⟨_,sigma_code rfl (.beta .refl) (.beta .refl) domain fam agree⟩

omit w in
theorem formation_kind (a b : Kind) (i j : Level) :
    sumKind a b = (formed .sigma a i b j).1 ∧
      ∀ ρ, denote ρ (.join i j) = denote ρ (formed .sigma a i b j).2 := by
  cases a <;> cases b <;> exact ⟨rfl,fun ρ => ((sigma_kind_level _ _ _ _).2 ρ).symm⟩

theorem view (p : Meaning ρ n k (sum A B) (sum C D) r) :
    ∃ (ka kb : Kind) (d : Rel) (c : Value → Rel), k = sumKind ka kb ∧ r = PairRel d c ∧
      Meaning ρ n ka A C d ∧
      (∀ x y, d x y → Meaning ρ n kb (plug x B) (plug y D) (c x)) ∧
      (∀ x y, d x y → c x = c y) := by
  rw [unfold_meaning] at p
  cases p with
  | atom _ a _ => exact False.elim (w.noSum a)
  | univ a _ _ => exact False.elim (sum_not_sort a)
  | pi a _ _ _ _ => exact False.elim (sum_not_pi a)
  | sigma kind a b domain fiber agree =>
    obtain ⟨da,ba⟩ := sum_injective a
    obtain ⟨dc,bc⟩ := sum_injective b
    rw [← unfold_meaning] at domain
    refine ⟨_,_,_,_,kind,rfl,replace_code domain da.symm dc.symm,?_,agree⟩
    intro x y xy
    have atIndex := fiber x y xy
    rw [← unfold_meaning] at atIndex
    exact replace_code atIndex (ba.symm.subst (one x)) (bc.symm.subst (one y))

-- Both projections of a strict sum are strict, including the second
-- projection after the caller supplies two related first fields.
theorem strict_fields (p : Meaning ρ n .strict (sum A B) (sum C D) r) :
    ∃ (d : Rel) (c : Value → Rel), Meaning ρ n .strict A C d ∧
      ∀ x y, d x y → Meaning ρ n .strict (plug x B) (plug y D) (c x) := by
  obtain ⟨ka,kb,d,c,k,_,dom,fib,_⟩ := view p
  obtain ⟨rfl,rfl⟩ := (sumKind_strict ka kb).mp k.symm
  exact ⟨d,c,dom,fib⟩

theorem projections (p : At ρ (sum A B) (sum C D) x y) :
    At ρ A C (field false x) (field false y) ∧
    At ρ (plug (field false x) B) (plug (field false y) D) (field true x) (field true y) := by
  obtain ⟨_,_,_,code,both⟩ := p
  obtain ⟨_,_,_,_,_,rfl,dom,fib,_⟩ := view code
  exact ⟨⟨_,_,_,dom,both.1⟩,⟨_,_,_,fib _ _ both.1,both.2⟩⟩

theorem components (code : Meaning ρ n k (sum A B) (sum C D) r)
    (first : At ρ A C x y) (second : At ρ (plug x B) (plug y D) t v) :
    At ρ (sum A B) (sum C D) (pair x t) (pair y v) := by
  obtain ⟨_,_,_,_,_,rfl,dom,fib,agree⟩ := view code
  obtain ⟨_,_,_,dx,xy⟩ := first
  cases unique dom dx (.beta .refl)
  have cod := fib x y xy
  obtain ⟨_,_,_,bt,tv⟩ := second
  cases unique cod bt (.beta .refl)
  have dp := (meaning_laws _ dom).relation
  have projected := dp.respects (dp.left xy) (.beta .refl) (project false x t).symm
  refine ⟨_,_,_,code,dp.respects xy (project false x t).symm (project false y v).symm,?_⟩
  rw [← agree _ _ projected]
  exact (meaning_laws _ cod).relation.respects tv (project true x t).symm (project true y v).symm

theorem extensional (code : Meaning ρ n k (sum A B) (sum C D) r)
    (first : At ρ A C (field false x) (field false y))
    (second : At ρ (plug (field false x) B) (plug (field false y) D) (field true x) (field true y)) :
    At ρ (sum A B) (sum C D) x y := by
  obtain ⟨_,_,_,_,_,rfl,dom,fib,_⟩ := view code
  obtain ⟨_,_,_,dx,xy⟩ := first
  cases unique dom dx (.beta .refl)
  obtain ⟨_,_,_,bt,tv⟩ := second
  cases unique (fib _ _ xy) bt (.beta .refl)
  exact ⟨_,_,_,code,xy,tv⟩

theorem eta (p : At ρ (sum A B) (sum C D) x y) :
    At ρ (sum A B) (sum C D) x (pair (field false y) (field true y)) := by
  obtain ⟨fst,snd⟩ := projections p
  obtain ⟨_,_,_,code,_⟩ := p
  have first := project false (field false y) (field true y)
  have second := project true (field false y) (field true y)
  apply extensional code (fst.rewrite (.beta .refl) first.symm)
  exact (snd.ordinary (.beta .refl) (first.symm.plug_arg _)).rewrite (.beta .refl) second.symm

#print axioms formation
#print axioms formation_kind
#print axioms strict_fields
#print axioms projections
#print axioms components
#print axioms extensional
#print axioms eta
end Omega.Consistency.Pairs
