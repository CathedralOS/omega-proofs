import Fundamental
import ContextualReduction

namespace Omega.Consistency.ProductReflection
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative

-- A constant codomain permits testing the semantic function space at one
-- argument. The comparison derivation itself may mention arbitrary dependent types.
inductive Simple where
  | sort (kind : Kind) (level : Level)
  | arrow (domain result : Simple)

def Simple.term (a : Simple) (n : Nat) : Tm n :=
  match a with
  | .sort k l => .univ k l
  | .arrow d c => .pi (d.term n) (c.term (n+1))

theorem Simple.term_sub (a : Simple) (s : Sub m n) : sub s (a.term m) = a.term n := by
  induction a generalizing m n with
  | sort => rfl
  | arrow _ _ lhs rhs => simp only [Simple.term,sub,lhs,rhs]

-- A product over Empty has no required fiber members. It therefore supplies
-- a code even in the lowest relevant universe of this realizability model.
private def relevantSample : Value := .pi EmptyCode (wk EmptyCode)

private theorem relevant_code (ρ : Nat → Nat) (rank : Nat) :
    Meaning ρ rank .relevant relevantSample relevantSample (Arrow Never (fun _ => Never)) :=
  pi_code (.beta .refl) (.beta .refl) (empty_code (.beta .refl) (.beta .refl))
    (fun _ _ h => False.elim h) (fun _ _ h => False.elim h)

private def sample : Simple → Value
  | .sort .strict _ => EmptyCode
  | .sort .relevant _ => relevantSample
  | .arrow d c => .lam (d.term 1) (wk (sample c))

private theorem sample_member (a : Simple)
    (typed : Meaning ρ n k (a.term 1) (a.term 1) r) : r (sample a) (sample a) := by
  induction a generalizing n k r with
  | sort kind l =>
    have atSort : At ρ (.univ kind l) (.univ kind l) (sample (.sort kind l)) (sample (.sort kind l)) := by
      apply at_universe.mpr
      cases kind with
      | strict => exact ⟨Never,empty_code (.beta .refl) (.beta .refl)⟩
      | relevant => exact ⟨_,relevant_code ρ _⟩
    obtain ⟨_,_,_,other,member⟩ := atSort
    cases unique typed other (.beta .refl)
    exact member
  | arrow d c _ ih =>
    obtain ⟨_,rel,fiber,rfl,_,cods,_⟩ := (pi_view typed).parts
    intro x y related
    have cod := cods x y related
    simp only [plug,Simple.term_sub] at cod
    have member := ih cod
    have step (x : Value) : Equal (.app (sample (.arrow d c)) x) (sample c) := by
      have e : Equal (.app (.lam (d.term 1) (wk (sample c))) x) (plug x (wk (sample c))) := .beta .contract
      rwa [plug_wk] at e
    exact (meaning_laws _ cod).relation.respects member (step x).symm (step y).symm

private def Same : Simple → Simple → Prop
  | .sort k l,.sort j m => k = j ∧ ∀ ρ, denote ρ l = denote ρ m
  | .arrow a b,.arrow c d => Same a c ∧ Same b d
  | _,_ => False

private theorem same_terms {a b : Simple} (h : Same a b) (n : Nat) : Equal (a.term n) (b.term n) := by
  induction a generalizing n b with
  | sort k l =>
    cases b with
    | sort j m => obtain ⟨rfl,levels⟩ := h; exact .level levels
    | arrow => exact False.elim h
  | arrow d c left right =>
    cases b with
    | sort => exact False.elim h
    | arrow c d => exact .pi (left h.1 _) (right h.2 _)

section
variable [w : World]

private theorem sort_pair (typed : Meaning ρ n k (.univ j l) (.univ h m) r) :
    Equal (Tm.univ j l : Value) (.univ h m) := by
  rw [unfold_meaning] at typed
  cases typed with
  | sigma _ a _ _ _ _ => exact False.elim (PairTerms.sum_not_sort a.symm)
  | univ a b _ => exact a.trans b.symm
  | pi a _ _ _ _ => exact False.elim (no_sort_pi a)
  | atom _ a _ => exact False.elim (w.noSort a)

private theorem mixed_pair (typed : Meaning ρ n k (.univ j l) (.pi X Y) r) : False := by
  rw [unfold_meaning] at typed
  cases typed with
  | sigma _ a _ _ _ _ => exact PairTerms.sum_not_sort a.symm
  | univ _ b _ => exact no_sort_pi b.symm
  | pi a _ _ _ _ => exact no_sort_pi a
  | atom _ _ b => exact w.noPi b

private theorem reflect (points : ∀ {n k r} (a : Simple), Meaning ρ n k (a.term 1) (a.term 1) r → ∃ x, r x x)
    (a b : Simple) (typed : Meaning ρ n k (a.term 1) (b.term 1) r) :
    Same a b := by
  induction a generalizing b n k r with
  | sort j l =>
    cases b with
    | sort h m => exact PiEquality.univ_injective (sort_pair typed)
    | arrow => exact False.elim (mixed_pair typed)
  | arrow d c idom icod =>
    cases b with
    | sort => exact False.elim (mixed_pair (meaning_laws _ typed).reverse)
    | arrow x y =>
      obtain ⟨_,_,_,_,dom,cods,_⟩ := (pi_view typed).parts
      have self := (meaning_laws _ dom).comp (meaning_laws _ dom).reverse (.beta .refl)
      obtain ⟨arg,chosen⟩ := points d self
      have cod := cods arg arg chosen
      simp only [plug,Simple.term_sub] at cod
      exact ⟨idom x dom,icod y cod⟩

theorem reflect_with_points (points : ∀ {n k r} (a : Simple), Meaning ρ n k (a.term 1) (a.term 1) r → ∃ x, r x x)
    (a b : Simple) (typed : Meaning ρ n k (a.term 1) (b.term 1) r) (m : Nat) : Equal (a.term m) (b.term m) :=
  same_terms (reflect points a b typed) m

end

theorem decoded_terms_equal (a b : Simple)
    (typed : Meaning ρ n k (a.term 1) (b.term 1) r) (m : Nat) : Equal (a.term m) (b.term m) :=
  reflect_with_points (fun shape code => ⟨_,sample_member shape code⟩) a b typed m

section
variable [w : World]

def RelatedCodes (ρ : Nat → Nat) (t v : Value) : Prop := ∃ n k r, Meaning ρ n k t v r

private theorem RelatedCodes.trans (a : RelatedCodes ρ x y) (b : RelatedCodes ρ y z) :
    RelatedCodes ρ x z := by
  obtain ⟨n,k,r,p⟩ := a
  obtain ⟨m,_,_,q⟩ := b
  let top := max n m
  have p' := upward p (m := top) (Nat.le_max_left _ _)
  have q' := upward q (m := top) (Nat.le_max_right _ _)
  exact ⟨top,k,r,(meaning_laws top p').comp q' (.beta .refl)⟩

theorem path_image (p : ContextualReduction.Path u Γ t v) (env : Envs ρ Γ σ σ) :
    Equal (sub σ t) (sub σ v) ∨ RelatedCodes ρ (sub σ t) (sub σ v) := by
  induction p with
  | refl => exact .inl (.beta .refl)
  | core h _ _ => exact .inl (h.subst σ)
  | atSort eq =>
    obtain ⟨r,c⟩ := at_universe.mp (fundamental eq ρ env)
    exact .inr ⟨_,_,r,c⟩
  | symm _ ih =>
    rcases ih with eq|⟨n,k,r,c⟩
    · exact .inl eq.symm
    · exact .inr ⟨n,k,r,(meaning_laws n c).reverse⟩
  | trans _ _ a b =>
    rcases a with l|c <;> rcases b with r|d
    · exact .inl (l.trans r)
    · obtain ⟨n,k,q,h⟩ := d; exact .inr ⟨n,k,q,replace_code h l.symm (.beta .refl)⟩
    · obtain ⟨n,k,q,h⟩ := c; exact .inr ⟨n,k,q,replace_code h (.beta .refl) r⟩
    · exact .inr (c.trans d)

-- The paired environment interprets every type conversion in the full
-- contextual judgment. Ordinary expansions can contain untypable subterms.
theorem interpret_path (p : ContextualReduction.Path u Γ t v) (typed : DependentRules.Sorted u Γ t)
    (env : Envs ρ Γ σ τ) : ∃ n k r, Meaning ρ n k (sub σ t) (sub τ v) r := by
  obtain ⟨i,j,source⟩ := typed
  obtain ⟨r,h⟩ := at_universe.mp (fundamental source ρ env)
  rcases path_image p env.right with e|c
  · exact ⟨_,_,r,replace_code h (.beta .refl) e⟩
  · exact RelatedCodes.trans ⟨_,_,r,h⟩ c

end

theorem path_at_simple_types {Γ : Ctx n} (a b : Simple)
    (env : Envs ρ Γ σ σ) (p : ContextualReduction.Path u Γ (a.term n) (b.term n)) :
    Equal (a.term n) (b.term n) := by
  rcases path_image p env with eq|⟨_,_,_,code⟩
  · simp only [Simple.term_sub] at eq
    let collapse : Sub 1 n := fun _ => .univ .strict (.lit 0)
    simpa only [Simple.term_sub] using eq.subst collapse
  · simp only [Simple.term_sub] at code
    exact decoded_terms_equal a b code n

-- No restriction on the intervening terms, ranks, strict, or eta rules.
-- Empty contexts always have an environment in the model.
theorem closed_simple_products (a b c d : Simple)
    (p : ContextualReduction.Path u .empty (.pi (a.term 0) (b.term 1)) (.pi (c.term 0) (d.term 1))) :
    Equal (a.term 0) (c.term 0) ∧ Equal (b.term 1) (d.term 1) := by
  let ρ : Nat → Nat := fun _ => 0
  have env : Envs ρ .empty (Fin.elim0 : VEnv 0) Fin.elim0 := .empty
  exact PiEquality.pi_injective (path_at_simple_types (.arrow a b) (.arrow c d) env p)

#print axioms decoded_terms_equal
#print axioms interpret_path
#print axioms path_at_simple_types
#print axioms closed_simple_products
end Omega.Consistency.ProductReflection
