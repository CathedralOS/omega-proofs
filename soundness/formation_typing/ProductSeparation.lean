import ContextualReduction
import ParallelPreservation

namespace Omega.FormationTyping.ProductSeparation
open Omega.Dependent Omega.IndexTyping DependentRules DependentPiInversion
open ContextualReduction (Path ProductInversion)

private theorem binderEnv (domains : Path u Γ A R) : Environment u (.ext Γ R) (.ext Γ A) Tm.var := by
  have env : Environment u Γ (.ext Γ A) (Tm.var ∘ Fin.succ) := fun i => by
    rw [← sub_ren,sub_vars]
    exact .var i.succ
  have lifted := domains.reindex env
  rw [← sub_ren,sub_vars,← sub_ren,sub_vars] at lifted
  intro i
  rw [sub_vars]
  exact Fin.cases (lifted.cast (.var 0)) (fun j => .var j.succ) i

private theorem under_sorted (domains : Path u Γ A R) (right : Sorted u (.ext Γ R) S) :
    Sorted u (.ext Γ A) S := by
  obtain ⟨k,i,h⟩ := right
  exact ⟨k,i,by simpa only [Contextual.Claim.substitute,sub_vars] using substitute h Tm.var _ (binderEnv domains)⟩

-- Two presentations of a product may use different ordinary reductions and
-- different universe levels. Both codomains are observed under the original binder.
def Presents (u : Nat) (Γ : Ctx n) (A : Tm n) (B : Tm (n+1)) (t : Tm n) : Prop :=
  ∃ C D, Declarative.Equal t (.pi C D) ∧ Path u Γ A C ∧ Path u (.ext Γ A) B D ∧
    Sorted u Γ C ∧ Sorted u (.ext Γ A) D

private theorem core_preserves (e : Declarative.Equal t v) : Presents u Γ A B t ↔ Presents u Γ A B v := by
  constructor
  · rintro ⟨C,D,p,rest⟩; exact ⟨C,D,e.symm.trans p,rest⟩
  · rintro ⟨C,D,p,rest⟩; exact ⟨C,D,e.trans p,rest⟩

theorem presents_product (right : Sorted u Γ R) (other : Sorted u (.ext Γ R) S) :
    Presents u Γ A B (.pi R S) ↔ Path u Γ A R ∧ Path u (.ext Γ A) B S := by
  constructor
  · rintro ⟨C,D,eq,ac,bd,c,d⟩
    obtain ⟨rc,sd⟩ := PiEquality.pi_injective eq
    have ar := ac.trans (.core rc.symm c right)
    exact ⟨ar,bd.trans (.core sd.symm d (under_sorted ar other))⟩
  · rintro ⟨ar,bs⟩
    exact ⟨R,S,.beta .refl,ar,bs,right,under_sorted ar other⟩

private theorem under_path (domains : Path u Γ A R) (right : Path u (.ext Γ R) F G) :
    Path u (.ext Γ A) F G := by
  simpa only [sub_vars] using right.reindex (binderEnv domains)

theorem preserves_presentations (l : Sorted u Γ X) (r : Sorted u Γ Y)
    (b : Sorted u (.ext Γ X) F) (c : Sorted u (.ext Γ Y) G) (domain : Path u Γ X Y)
    (cod : Path u (.ext Γ X) F G) : Presents u Γ A B (.pi X F) ↔ Presents u Γ A B (.pi Y G) := by
  rw [presents_product l b,presents_product r c]
  constructor
  · rintro ⟨ax,bf⟩
    exact ⟨ax.trans domain,bf.trans (under_path ax cod)⟩
  · rintro ⟨ay,bg⟩
    have ax := ay.trans domain.symm
    exact ⟨ax,bg.trans (under_path ax cod.symm)⟩

-- An argument may change by strict irrelevance or eta. If a common family
-- exposes a product before specialization, neither application can cross the test.
theorem typed_family_preserves {Γ : Ctx n} {P : Tm n} {X : Tm (n+1)} {F : Tm (n+2)}
    (parameter : HasD u Γ P (.univ kp p)) (domain : HasD u (.ext Γ P) X (.univ kd i))
    (body : HasD u (.ext (.ext Γ P) X) F (.univ kc j)) (si : i.Scoped u) (sj : j.Scoped u)
    (arguments : EqD u Γ x y P) (left : Declarative.Equal t (plug x (.pi X F)))
    (right : Declarative.Equal v (plug y (.pi X F))) : Presents u Γ A B t ↔ Presents u Γ A B v := by
  obtain ⟨parts,_⟩ := contextual_instance parameter domain body si sj arguments
  have domains := Path.atSort parts.domain
  have cods := Path.atSort parts.codomain
  have ls : Sorted u _ _ := ⟨_,_,(typed_sides parts.domain).1⟩
  have rs : Sorted u _ _ := ⟨_,_,(typed_sides parts.domain).2⟩
  have lc : Sorted u _ _ := ⟨_,_,(typed_sides parts.codomain).1⟩
  have rc : Sorted u _ _ := ⟨_,_,(typed_sides parts.codomain).2⟩
  exact (core_preserves left).trans ((preserves_presentations ls rs lc (under_sorted domains.symm rc) domains cods).trans
    (core_preserves right).symm)

private theorem lambda_cannot_present {Γ : Ctx n} : ¬ Presents u Γ A B (.lam X t) := by
  rintro ⟨C,D,eq,_⟩
  exact PiEquality.lambda_not_product eq

-- Each constructor retains the premises of the single inference. An application
-- must change its function or its argument beyond ordinary beta/universe equality.
inductive Critical (u : Nat) (Γ : Ctx n) (A : Tm n) (B : Tm (n+1)) : Tm n → Tm n → Prop where
  | strict : HasD u Γ P (.univ .strict l) → HasD u Γ t P → HasD u Γ v P →
      (¬ (Presents u Γ A B t ↔ Presents u Γ A B v)) → Critical u Γ A B t v
  | eta : HasD u Γ f (.pi X Y) → Sorted u Γ (.pi X Y) → Presents u Γ A B f →
      Critical u Γ A B f (.lam X (FunctionEta.freshApp f))
  | app : EqD u Γ f g (.pi X Y) → EqD u Γ a b X →
      HasD u Γ (.app f a) (plug a Y) → HasD u Γ (.app g b) (plug a Y) →
      (¬ (Declarative.Equal f g ∧ Declarative.Equal a b)) →
      (¬ (Presents u Γ A B (.app f a) ↔ Presents u Γ A B (.app g b))) →
      Critical u Γ A B (.app f a) (.app g b)

private def Cut (u : Nat) (Γ : Ctx n) (A : Tm n) (B : Tm (n+1)) (a b T : Tm n) : Prop :=
  ∃ x y, EqD u Γ a x T ∧ EqD u Γ x y T ∧ EqD u Γ y b T ∧
    (Critical u Γ A B x y ∨ Critical u Γ A B y x)

private theorem here (h : EqD u Γ a b T) (edge : Critical u Γ A B a b) : Cut u Γ A B a b T := by
  obtain ⟨l,r⟩ := typed_sides h
  exact ⟨a,b,.coreEq l l (.beta .refl),h,.coreEq r r (.beta .refl),.inl edge⟩

private def Analyze (u : Nat) (Γ : Ctx n) (A : Tm n) (B : Tm (n+1)) : Contextual.Claim n → Prop
  | .typing .. => True
  | .conversion a b T => (Presents u Γ A B a ↔ Presents u Γ A B b) ∨ Cut u Γ A B a b T

private theorem classify (d : Derivation u Γ c) : ∀ A B, Analyze u Γ A B c := by
  classical
  induction d with
  | var | sort | pi | lam | app | coreConvert | convert => exact fun _ _ => trivial
  | coreEq _ _ e _ _ => exact fun _ _ => .inl (core_preserves e)
  | @strict n Γ P l t v p a b _ _ _ =>
    intro A B
    by_cases h : Presents u Γ A B t ↔ Presents u Γ A B v
    · exact .inl h
    · exact .inr (here (.strict p a b) (.strict p a b h))
  | @eta n Γ f X Y k l fn s exp _ _ _ =>
    intro A B
    by_cases h : Presents u Γ A B f
    · exact .inr (here (.eta fn s exp) (.eta fn ⟨_,_,s⟩ h))
    · exact .inl ⟨fun t => False.elim (h t),fun t => False.elim (lambda_cannot_present t)⟩
  | lambdaEq => exact fun _ _ => .inl ⟨fun h => False.elim (lambda_cannot_present h),fun h => False.elim (lambda_cannot_present h)⟩
  | @appEq n Γ f g X Y a b fe ae l r _ _ _ _ =>
    intro A B
    by_cases h : Presents u Γ A B (.app f a) ↔ Presents u Γ A B (.app g b)
    · exact .inl h
    · exact .inr (here (.appEq fe ae l r) (.app fe ae l r (fun ⟨p,q⟩ => h (core_preserves (.app p q))) h))
  | symm _ ih =>
    intro A B
    rcases ih A B with h|⟨x,y,ax,xy,yb,edge⟩
    · exact .inl h.symm
    · exact .inr ⟨y,x,.symm yb,.symm xy,.symm ax,edge.symm⟩
  | trans p q ih jh =>
    intro A B
    rcases ih A B with h|⟨x,y,ax,xy,yb,edge⟩
    · rcases jh A B with j|⟨x,y,bx,xy,yc,edge⟩
      · exact .inl (h.trans j)
      · exact .inr ⟨x,y,.trans p bx,xy,yc,edge⟩
    · exact .inr ⟨x,y,ax,xy,.trans yb q,edge⟩
  | atType _ e t ih _ =>
    intro A B
    rcases ih A B with h|⟨x,y,ax,xy,yb,edge⟩
    · exact .inl h
    · exact .inr ⟨x,y,.atType ax e t,.atType xy e t,.atType yb e t,edge⟩
  | transportEq _ e t ih _ _ =>
    intro A B
    rcases ih A B with h|⟨x,y,ax,xy,yb,edge⟩
    · exact .inl h
    · exact .inr ⟨x,y,.transportEq ax e t,.transportEq xy e t,.transportEq yb e t,edge⟩

def Crossing (u : Nat) (Γ : Ctx n) (A : Tm n) (B : Tm (n+1)) (t v : Tm n) : Prop :=
  ∃ x y k l, Path u Γ t x ∧ EqD u Γ x y (.univ k l) ∧ Path u Γ y v ∧
    (Critical u Γ A B x y ∨ Critical u Γ A B y x)

private theorem inspect (p : Path u Γ t v) :
    (Presents u Γ A B t ↔ Presents u Γ A B v) ∨ Crossing u Γ A B t v := by
  induction p with
  | refl => exact .inl Iff.rfl
  | core eq _ _ => exact .inl (core_preserves eq)
  | atSort eq =>
    rcases classify eq A B with h | ⟨x,y,a,b,c,edge⟩
    · exact .inl h
    · exact .inr ⟨x,y,_,_,.atSort a,b,.atSort c,edge⟩
  | symm _ ih =>
    rcases ih with h|⟨x,y,k,l,a,b,c,e⟩
    · exact .inl h.symm
    · exact .inr ⟨y,x,k,l,c.symm,.symm b,a.symm,e.symm⟩
  | trans p q ih jh =>
    rcases ih with h|⟨x,y,k,l,a,b,c,e⟩
    · rcases jh with j|⟨x,y,k,l,a,b,c,e⟩
      · exact .inl (h.trans j)
      · exact .inr ⟨x,y,k,l,p.trans a,b,c,e⟩
    · exact .inr ⟨x,y,k,l,a,b,c.trans q,e⟩

private theorem ends (p : Path u Γ t v) : t = v ∨ Sorted u Γ t ∧ Sorted u Γ v := by
  induction p with
  | refl => exact .inl rfl
  | core _ a b => exact .inr ⟨a,b⟩
  | atSort eq => exact .inr ⟨⟨_,_,(typed_sides eq).1⟩,⟨_,_,(typed_sides eq).2⟩⟩
  | symm _ ih => exact ih.elim (fun h => .inl h.symm) (fun h => .inr h.symm)
  | trans _ _ l r =>
    rcases l with rfl|⟨a,b⟩
    · exact r
    · rcases r with rfl|⟨_,c⟩
      · exact .inr ⟨a,b⟩
      · exact .inr ⟨a,c⟩

theorem components_or_crossing (p : Path u Γ (.pi A B) (.pi R S)) :
    (Path u Γ A R ∧ Path u (.ext Γ A) B S) ∨ Crossing u Γ A B (.pi A B) (.pi R S) := by
  rcases ends p with eq|⟨⟨_,_,l⟩,⟨_,_,r⟩⟩
  · cases eq; exact .inl ⟨.refl,.refl⟩
  obtain ⟨a,b⟩ := pi_formation l
  obtain ⟨c,d⟩ := pi_formation r
  rcases inspect (A := A) (B := B) p with h | found
  · exact .inl ((presents_product c d).mp (h.mp ((presents_product a b).mpr ⟨.refl,.refl⟩)))
  · exact .inr found

-- The first two possible crossings would give the same term two incompatible
-- typings. The ordinary calculus already rules out both combinations.
theorem ordinary_strict_disjoint (formed : Declarative.Formed u Γ)
    (asType : Declarative.Derives u Γ t (.univ k l)) (asProof : Declarative.Derives u Γ t P)
    (strict : Declarative.Derives u Γ P (.univ .strict q)) : False := by
  have sc := (asType.scope formed.scope).2
  have same := Declarative.type_unique asType asProof
  have clash := ParallelPreservation.sort_kind formed same (.sort sc) strict
  cases clash

theorem ordinary_function_disjoint (asType : Declarative.Derives u Γ t (.univ k l))
    (asFunction : Declarative.Derives u Γ t (.pi X Y)) : False :=
  PiEquality.universe_not_product (Declarative.type_unique asType asFunction)

-- These two separation properties and the interpretation of application at
-- a universe suffice even when the ambient path contains arbitrary transports.
structure TypeShape (u : Nat) : Prop where
  strict : ∀ {n} {Γ : Ctx n} {t P k l q}, Formed u Γ → HasD u Γ t (.univ k l) →
    HasD u Γ t P → HasD u Γ P (.univ .strict q) → False
  function : ∀ {n} {Γ : Ctx n} {t X Y k l}, Formed u Γ → HasD u Γ t (.univ k l) →
    HasD u Γ t (.pi X Y) → False
  application : ∀ {n} {Γ : Ctx n} {f g x y X Y k l} (A : Tm n) (B : Tm (n+1)), Formed u Γ →
    EqD u Γ f g (.pi X Y) → EqD u Γ x y X →
    HasD u Γ (.app f x) (plug x Y) → HasD u Γ (.app g y) (plug x Y) →
    EqD u Γ (.app f x) (.app g y) (.univ k l) →
    (¬ (Declarative.Equal f g ∧ Declarative.Equal x y)) →
    (Presents u Γ A B (.app f x) ↔ Presents u Γ A B (.app g y))

private theorem no_edge (h : TypeShape u) (formed : Formed u Γ) (compare : EqD u Γ x y (.univ k l))
    (edge : Critical u Γ A B x y) : False := by
  cases edge with
  | strict p t _ _ => exact h.strict formed (typed_sides compare).1 t p
  | eta f _ _ => exact h.function formed (typed_sides compare).1 f
  | app fe arg left right noncore changes => exact changes (h.application A B formed fe arg left right compare noncore)

theorem invert_of_type_shape (h : TypeShape u) : ProductInversion u := by
  intro n Γ A R B S formed p
  rcases components_or_crossing p with parts|⟨x,y,k,l,_,eq,_,direction⟩
  · exact parts
  · rcases direction with edge|edge
    · exact False.elim (no_edge h formed eq edge)
    · exact False.elim (no_edge h formed (.symm eq) edge)

#print axioms presents_product
#print axioms typed_family_preserves
#print axioms components_or_crossing
#print axioms ordinary_strict_disjoint
#print axioms ordinary_function_disjoint
#print axioms invert_of_type_shape
end Omega.FormationTyping.ProductSeparation
