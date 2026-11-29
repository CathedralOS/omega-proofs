import ProductReflection
import ProductSeparation

namespace Omega.Consistency.TypingShape
open Omega.Dependent Omega.FormationTyping Declarative DependentRules DependentPiInversion ProductReflection
open ContextualReduction (Path)
variable [w : World]

-- An observation applies actual arguments to successive function types and
-- distinguishes a remaining universe (false) from a product or opaque atom (true).
inductive Probe (ρ : Nat → Nat) : Value → List Value → Bool → Prop where
  | sort : Equal t (.univ k l) → Probe ρ t [] false
  | atom : w.atom t → Probe ρ t [] true
  | sum : Equal t (PairTerms.sum A B) → Probe ρ t [] true
  | product : Equal t (.pi A B) → Probe ρ t [] true
  | arg : Equal t (.pi A B) → At ρ A A x x → Probe ρ (plug x B) xs b → Probe ρ t (x::xs) b

private theorem Probe.replace (p : Probe ρ t xs b) (e : Equal t v) : Probe ρ v xs b := by
  cases p with
  | sort h => exact .sort (e.symm.trans h)
  | atom h => exact .atom (w.move h e)
  | sum h => exact .sum (e.symm.trans h)
  | product h => exact .product (e.symm.trans h)
  | arg h a tail => exact .arg (e.symm.trans h) a tail

private theorem from_sort (h : Probe ρ (.univ k l) xs b) : xs = [] ∧ b = false := by
  cases h with
  | sort => exact ⟨rfl,rfl⟩
  | atom a => exact False.elim (w.noSort a)
  | sum e => exact False.elim (PairTerms.sum_not_sort e.symm)
  | product e | arg e => exact False.elim (no_sort_pi e)

private theorem from_product (h : Probe ρ (.pi A B) [] b) : b = true := by
  cases h with
  | sort e => exact False.elim (no_sort_pi e.symm)
  | product | sum => rfl
  | atom a => exact False.elim (w.noPi a)

private theorem from_argument (h : Probe ρ (.pi A B) (x::xs) b) :
    At ρ A A x x ∧ Probe ρ (plug x B) xs b := by
  cases h with
  | arg e x tail =>
    obtain ⟨ac,bd⟩ := PiEquality.pi_injective e
    exact ⟨x.ordinary ac.symm ac.symm,tail.replace (bd.symm.subst _)⟩

private theorem same_answer (p : Probe ρ t xs i) (q : Probe ρ t xs j) : i = j := by
  induction p with
  | sort e => exact (from_sort (q.replace e)).2.symm
  | atom h =>
    cases q with
    | sort e => exact False.elim (w.noSort (w.move h e))
    | atom | product | sum => rfl
  | sum e =>
    cases q with
    | sort q => exact False.elim (PairTerms.sum_not_sort (e.symm.trans q))
    | atom | product | sum => rfl
  | product e => exact (from_product (q.replace e)).symm
  | arg e _ _ ih => exact ih (from_argument (q.replace e)).2

private theorem Probe.semantic (p : Probe ρ L xs b) (code : Meaning ρ n k L R r) : Probe ρ R xs b := by
  induction p generalizing R n k r with
  | sort e =>
    rw [unfold_meaning] at code
    cases code with
    | atom _ h _ => exact False.elim (w.noSort (w.move h e))
    | sigma _ h _ _ _ _ => exact False.elim (PairTerms.sum_not_sort (h.symm.trans e))
    | univ _ h _ => exact .sort h
    | pi h _ _ _ _ => exact False.elim (no_sort_pi (e.symm.trans h))
  | atom h =>
    rw [unfold_meaning] at code
    cases code with
    | sigma _ left _ _ _ _ => exact False.elim (w.noSum (w.move h left))
    | atom _ _ right => exact .atom right
    | univ left _ _ => exact False.elim (w.noSort (w.move h left))
    | pi left _ _ _ _ => exact False.elim (w.noPi (w.move h left))
  | sum e =>
    rw [unfold_meaning] at code
    cases code with
    | sigma _ _ right _ _ _ => exact .sum right
    | atom _ h _ => exact False.elim (w.noSum (w.move h e))
    | univ h _ _ => exact False.elim (PairTerms.sum_not_sort (e.symm.trans h))
    | pi h _ _ _ _ => exact False.elim (PairTerms.sum_not_pi (e.symm.trans h))
  | product e =>
    rw [unfold_meaning] at code
    cases code with
    | sigma _ h _ _ _ _ => exact False.elim (PairTerms.sum_not_pi (h.symm.trans e))
    | atom _ h _ => exact False.elim (w.noPi (w.move h e))
    | univ h _ _ => exact False.elim (no_sort_pi (h.symm.trans e))
    | pi _ h _ _ _ => exact .product h
  | @arg t A B x xs b e argument tail ih =>
    rw [unfold_meaning] at code
    cases code with
    | sigma _ h _ _ _ _ => exact False.elim (PairTerms.sum_not_pi (h.symm.trans e))
    | atom _ h _ => exact False.elim (w.noPi (w.move h e))
    | univ h _ _ => exact False.elim (no_sort_pi (h.symm.trans e))
    | pi left right dom fiber _ =>
      obtain ⟨ac,bd⟩ := PiEquality.pi_injective (e.symm.trans left)
      obtain ⟨_,_,_,self,member⟩ := argument.ordinary ac ac
      rw [← unfold_meaning] at dom
      cases unique dom self (.beta .refl)
      have pair := fiber x x member
      rw [← unfold_meaning] at pair
      have same := (meaning_laws _ dom).reverse
      exact .arg right ⟨_,_,_,(meaning_laws _ same).comp dom (.beta .refl),member⟩
        (ih (replace_code pair (bd.symm.subst _) (.beta .refl)))

private theorem Probe.along (query : Probe ρ (sub σ L) xs b) (path : Path u Γ L R) (env : Envs ρ Γ σ σ) :
    Probe ρ (sub σ R) xs b := by
  rcases path_image path env with e | ⟨_,_,_,p⟩
  · exact query.replace e
  · exact query.semantic p

-- The syntax of the subject chooses the induction. A typed application
-- adds its argument to the probe; a lambda consumes it in the original body.
theorem typings_agree (t : Tm n) {Γ : Ctx n} (formed : DependentRules.Formed u Γ) (env : Envs ρ Γ σ σ)
    (tl : HasD u Γ t L) (tr : HasD u Γ t R)
    (left : Probe ρ (sub σ L) xs i) (right : Probe ρ (sub σ R) xs j) : i = j := by
  induction t generalizing xs i j with
  | var =>
    exact same_answer (left.along (ContextualReduction.variable_origin formed tl).symm env)
      (right.along (ContextualReduction.variable_origin formed tr).symm env)
  | univ =>
    exact same_answer (left.along (ContextualReduction.sort_origin formed tl).symm env)
      (right.along (ContextualReduction.sort_origin formed tr).symm env)
  | pi =>
    obtain ⟨_,_,l⟩ := ContextualReduction.pi_origin formed tl
    obtain ⟨_,_,r⟩ := ContextualReduction.pi_origin formed tr
    exact (from_sort (left.along l.symm env)).2.trans (from_sort (right.along r.symm env)).2.symm
  | lam A b _ body =>
    obtain ⟨C,⟨_,_,dom⟩,bc,l⟩ := ContextualReduction.lambda_origin formed tl
    obtain ⟨D,_,bd,r⟩ := ContextualReduction.lambda_origin formed tr
    have lp := left.along l.symm env
    have rp := right.along r.symm env
    cases xs with
    | nil => exact (from_product lp).trans (from_product rp).symm
    | cons x rest =>
      obtain ⟨arg,a⟩ := from_argument lp
      obtain ⟨_,q⟩ := from_argument rp
      simp only [Coherence.instantiate] at a q
      exact body (.ext formed dom) (.ext env arg) bc bd a q
  | app f a fn _ =>
    obtain ⟨A,B,fa,xa,l⟩ := ContextualReduction.application_origin formed tl
    obtain ⟨C,D,fb,xb,r⟩ := ContextualReduction.application_origin formed tr
    have lp := left.along l.symm env
    have rp := right.along r.symm env
    simp only [sub_plug] at lp rp
    exact fn formed env fa fb (.arg (.beta .refl) (fundamental xa ρ env) lp)
      (.arg (.beta .refl) (fundamental xb ρ env) rp)

theorem function_disjoint (formed : DependentRules.Formed u Γ) (env : Envs ρ Γ σ σ)
    (type : HasD u Γ t (.univ k l)) (fn : HasD u Γ t (.pi A B)) : False := by
  have clash := typings_agree t formed env type fn (.sort (.beta .refl)) (.product (.beta .refl))
  cases clash

private theorem strict_head (p : Meaning ρ rank .strict T R r) : Probe ρ T [] true := by
  rw [unfold_meaning] at p
  cases p with
  | atom _ h _ => exact .atom h
  | sigma _ h _ _ _ _ => exact .sum h
  | pi h _ _ _ _ => exact .product h

theorem strict_disjoint (formed : DependentRules.Formed u Γ) (env : Envs ρ Γ σ σ)
    (type : HasD u Γ t (.univ k l)) (proof : HasD u Γ t P) (strict : HasD u Γ P (.univ .strict q)) : False := by
  obtain ⟨r,code⟩ := at_universe.mp (fundamental strict ρ env)
  have clash := typings_agree t formed env type proof (.sort (.beta .refl)) (strict_head code)
  cases clash

-- Both surrounding paths and the orientation of the original application
-- inference survive. At least one child changes beyond ordinary equality.
inductive Application (u : Nat) (Γ : Ctx n) (A : Tm n) (B : Tm (n+1)) : Tm n → Tm n → Prop where
  | compare : EqD u Γ f g (.pi X Y) → EqD u Γ x y X →
      HasD u Γ (.app f x) (plug x Y) → HasD u Γ (.app g y) (plug x Y) →
      (¬ (Equal f g ∧ Equal x y)) →
      (¬ (ProductSeparation.Presents u Γ A B (.app f x) ↔ ProductSeparation.Presents u Γ A B (.app g y))) →
      Application u Γ A B (.app f x) (.app g y)

private theorem application_edge (formed : DependentRules.Formed u Γ) (env : Envs ρ Γ σ σ)
    (compared : EqD u Γ x y (.univ k l)) (edge : ProductSeparation.Critical u Γ A B x y) : Application u Γ A B x y := by
  cases edge with
  | strict s a _ _ => exact False.elim (strict_disjoint formed env (typed_sides compared).1 a s)
  | eta f _ _ => exact False.elim (function_disjoint formed env (typed_sides compared).1 f)
  | app f a x y h p => exact .compare f a x y h p

def ApplicationCrossing (u : Nat) (Γ : Ctx n) (A : Tm n) (B : Tm (n+1)) (L R : Tm n) : Prop :=
  ∃ x y k l, Path u Γ L x ∧ EqD u Γ x y (.univ k l) ∧ Path u Γ y R ∧
    (Application u Γ A B x y ∨ Application u Γ A B y x)

theorem components_or_application (formed : DependentRules.Formed u Γ) (env : Envs ρ Γ σ σ)
    (path : Path u Γ (.pi A B) (.pi R S)) :
    (Path u Γ A R ∧ Path u (.ext Γ A) B S) ∨ ApplicationCrossing u Γ A B (.pi A B) (.pi R S) := by
  rcases ProductSeparation.components_or_crossing path with parts|⟨x,y,k,l,head,eq,tail,edge⟩
  · exact .inl parts
  · exact .inr ⟨x,y,k,l,head,eq,tail,edge.imp (application_edge formed env eq) (application_edge formed env (.symm eq))⟩

omit w in
theorem closed_components_or_application (path : Path u .empty (.pi A B) (.pi R S)) :
    (Path u .empty A R ∧ Path u (.ext .empty A) B S) ∨ ApplicationCrossing u .empty A B (.pi A B) (.pi R S) :=
  components_or_application .empty (Envs.empty (ρ := fun _ => 0) (σ := Fin.elim0) (τ := Fin.elim0)) path

#print axioms typings_agree
#print axioms function_disjoint
#print axioms strict_disjoint
#print axioms components_or_application
#print axioms closed_components_or_application
end Omega.Consistency.TypingShape
