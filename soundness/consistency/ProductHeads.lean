import OpenContext

namespace Omega.Consistency.ProductHeads
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative DependentPiInversion PiEquality
open ContextualReduction (Path)
open OpenContext (opaqueWorld)
local instance : World := opaqueWorld

-- Identifying variable names cannot manufacture a beta redex. Even when
-- the renaming is not injective, every parallel reduction lifts to the input.
private theorem pull_step {x y : Tm n} (p : Parallel x y) :
    ∀ {m} (t : Tm m) (f : Ren m n), ren f t = x → ∃ v, Parallel t v ∧ ren f v = y := by
  induction p with
  | var =>
    intro m t f e
    cases t <;> try solve | cases e
    exact ⟨_,.var _,e⟩
  | univ levels =>
    intro m t f e
    cases t <;> try solve | cases e
    cases e
    exact ⟨_,.univ levels,rfl⟩
  | pi _ _ i j | lam _ _ i j | app _ _ i j =>
    intro m t f e
    cases t <;> try solve | cases e
    first
    | obtain ⟨a,b⟩ := Tm.pi.inj e
      obtain ⟨c,lc,rc⟩ := i _ _ a
      obtain ⟨d,ld,rd⟩ := j _ _ b
      exact ⟨_,.pi lc ld,by simp only [ren,rc,rd]⟩
    | obtain ⟨a,b⟩ := Tm.lam.inj e
      obtain ⟨c,lc,rc⟩ := i _ _ a
      obtain ⟨d,ld,rd⟩ := j _ _ b
      exact ⟨_,.lam lc ld,by simp only [ren,rc,rd]⟩
    | obtain ⟨a,b⟩ := Tm.app.inj e
      obtain ⟨c,lc,rc⟩ := i _ _ a
      obtain ⟨d,ld,rd⟩ := j _ _ b
      exact ⟨_,.app lc ld,by simp only [ren,rc,rd]⟩
  | contract _ _ body arg =>
    intro m t f e
    cases t <;> try solve | cases e
    rename_i fn a
    obtain ⟨fe,ae⟩ := Tm.app.inj e
    cases fn <;> try solve | cases fe
    obtain ⟨_,be⟩ := Tm.lam.inj fe
    obtain ⟨b',bb,rb⟩ := body _ _ be
    obtain ⟨a',aa,ra⟩ := arg _ _ ae
    exact ⟨plug a' b',.contract bb aa,by rw [ren_plug,rb,ra]⟩

private theorem pull_steps {x y : Tm n} (p : Steps x y) :
    ∀ {m} (t : Tm m) (f : Ren m n), ren f t = x → ∃ v, Steps t v ∧ ren f v = y := by
  induction p with
  | refl => exact fun t _ e => ⟨t,.refl,e⟩
  | cons one _ ih =>
    intro m t f eq
    obtain ⟨v,step,exactly⟩ := pull_step one t f eq
    obtain ⟨z,steps,final⟩ := ih v f exactly
    exact ⟨z,.cons step steps,final⟩

def ExposesProduct (t : Tm n) : Prop := ∃ A B, Steps t (.pi A B)

private theorem product_before_renaming (t : Tm m) (f : Ren m n) (h : Equal (ren f t) (.pi A B)) :
    ExposesProduct t := by
  obtain ⟨_,p,q⟩ := equal_join h
  obtain ⟨_,_,rfl,_,_⟩ := pi_descendants q rfl
  obtain ⟨v,steps,eq⟩ := pull_steps p t f rfl
  cases v <;> try solve | cases eq
  exact ⟨_,_,steps⟩

private theorem universe_before_renaming (t : Tm m) (f : Ren m n) (h : Equal (ren f t) (.univ k l)) :
    ∃ q, Steps t (.univ k q) ∧ ∀ η, denote η l = denote η q := by
  obtain ⟨_,p,s⟩ := equal_join h
  obtain ⟨q,rfl,levels⟩ := univ_descendants s rfl
  obtain ⟨v,steps,eq⟩ := pull_steps p t f rfl
  cases v <;> try solve | cases eq
  cases eq
  exact ⟨_,steps,levels⟩

private theorem symbol_sub (t : Tm n) :
    sub (OpenContext.symbols n) t = ren (fun _ => (0 : Fin 1)) t := by
  rw [← sub_vars (ren _ t), sub_ren]
  rfl

private theorem code_pi (p : Meaning ρ n k t v r) (left : Equal t (.pi A B)) :
    ∃ C D, Equal v (.pi C D) := by
  rw [unfold_meaning] at p
  cases p with
  | sigma _ h _ _ _ _ => exact False.elim (PairTerms.sum_not_pi (h.symm.trans left))
  | atom _ a _ => exact False.elim (opaqueWorld.noPi (opaqueWorld.move a left))
  | univ h _ _ => exact False.elim (no_sort_pi (h.symm.trans left))
  | pi _ h _ _ _ => exact ⟨_,_,h⟩

private theorem code_sort (p : Meaning ρ n k t v r) (left : Equal t (.univ j l)) :
    Equal v (.univ j l) := by
  rw [unfold_meaning] at p
  cases p with
  | sigma _ h _ _ _ _ => exact False.elim (PairTerms.sum_not_sort (h.symm.trans left))
  | atom _ a _ => exact False.elim (opaqueWorld.noSort (opaqueWorld.move a left))
  | pi h _ _ _ _ => exact False.elim (no_sort_pi (left.symm.trans h))
  | univ h q _ => exact q.trans (h.symm.trans left)

theorem product_head {Γ : Ctx n} (formed : DependentRules.Formed u Γ) (p : Path u Γ t v) (left : Equal t (.pi A B)) :
    ExposesProduct v := by
  let f : Ren n 1 := fun _ => 0
  have env := OpenContext.symbol_environment formed (fun _ => 0)
  rcases ProductReflection.path_image p env with eq|⟨_,_,_,code⟩
  · rw [symbol_sub,symbol_sub] at eq
    exact product_before_renaming v f (eq.symm.trans (left.rename f))
  · rw [symbol_sub,symbol_sub] at code
    obtain ⟨_,_,e⟩ := code_pi code (left.rename f)
    exact product_before_renaming v f e

theorem universe_head {Γ : Ctx n} (formed : DependentRules.Formed u Γ) (p : Path u Γ t v) (left : Equal t (.univ j l)) :
    ∃ q, Steps v (.univ j q) ∧ ∀ η, denote η l = denote η q := by
  let f : Ren n 1 := fun _ => 0
  have env := OpenContext.symbol_environment formed (fun _ => 0)
  rcases ProductReflection.path_image p env with eq|⟨_,_,_,code⟩
  · rw [symbol_sub,symbol_sub] at eq
    exact universe_before_renaming v f (eq.symm.trans (left.rename f))
  · rw [symbol_sub,symbol_sub] at code
    exact universe_before_renaming v f (code_sort code (left.rename f))

private theorem application_heads (formed : DependentRules.Formed u Γ) (eq : EqD u Γ x y (.univ k l))
    (edge : TypingShape.Application u Γ A B x y) : ExposesProduct x ∧ ExposesProduct y := by
  classical
  cases edge with
  | @compare f g X Y a b _ _ _ _ _ crosses =>
    have path := Path.atSort eq
    by_cases left : ProductSeparation.Presents u Γ A B (.app f a)
    · obtain ⟨_,_,view,_⟩ := left
      exact ⟨product_head formed .refl view, product_head formed path view⟩
    · have right : ProductSeparation.Presents u Γ A B (.app g b) := by
        apply Classical.byContradiction
        exact fun noRight => crosses ⟨fun h => False.elim (left h),fun h => False.elim (noRight h)⟩
      obtain ⟨_,_,view,_⟩ := right
      exact ⟨product_head formed path.symm view,product_head formed .refl view⟩

-- Each side of the outstanding application comparison has an actual raw
-- reduction sequence to a Pi. What remains is relating their components.
theorem components_or_exposed_application (formed : DependentRules.Formed u Γ)
    (p : Path u Γ (.pi A B) (.pi R S)) : (Path u Γ A R ∧ Path u (.ext Γ A) B S) ∨
    ∃ x y k l, Path u Γ (.pi A B) x ∧ EqD u Γ x y (.univ k l) ∧ Path u Γ y (.pi R S) ∧
      ExposesProduct x ∧ ExposesProduct y ∧
      (TypingShape.Application u Γ A B x y ∨ TypingShape.Application u Γ A B y x) := by
  rcases OpenContext.components_or_application formed p with parts | ⟨x,y,k,l,left,eq,right,edge⟩
  · exact .inl parts
  · have both := edge.elim (application_heads formed eq) (fun h => (application_heads formed (.symm eq) h).symm)
    exact .inr ⟨x,y,k,l,left,eq,right,both.1,both.2,edge⟩

#print axioms product_head
#print axioms universe_head
#print axioms components_or_exposed_application
end Omega.Consistency.ProductHeads
