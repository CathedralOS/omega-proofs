import DependentPiInversion

namespace Omega.FormationTyping.UniverseSeparation
open Omega.Dependent Omega.IndexTyping Declarative Contextual DependentRules
open DependentPiInversion (HasD EqD)

-- The only way the original sort rule assigns a different type to a literal
-- universe is a path of the existing two conversion rules.
def Retype (u : Nat) (Γ : Ctx n) (S T : Tm n) : Prop :=
  ∃ k l, HasD u Γ T (.univ k l) ∧ (Equal S T ∨ EqD u Γ S T (.univ k l))

private theorem extend_steps {r : α → α → Prop} (path : Preservation.Steps r a b) (last : r b c) :
    Preservation.Steps r a c := by
  induction path with
  | refl => exact .next last (.refl _)
  | next e _ ih => exact .next e (ih last)

private def Origin (u : Nat) (Γ : Ctx n) : Claim n → Prop
  | .typing (.univ _ l) T => l.Scoped u ∧ Preservation.Steps (Retype u Γ) (.univ .relevant (.next l)) T
  | _ => True

private theorem retype_origin {t : Tm n} (h : Origin u Γ (.typing t S)) (step : Retype u Γ S T) :
    Origin u Γ (.typing t T) := by
  cases t <;> first | trivial | exact ⟨h.1,extend_steps h.2 step⟩

private theorem origin (d : Derivation u Γ claim) : Origin u Γ claim := by
  induction d with
  | var | pi | lam | app | coreEq | strict | eta | lambdaEq | appEq | symm | trans | atType | transportEq => trivial
  | sort h => exact ⟨h,.refl _⟩
  | coreConvert source eq target ih _ =>
    exact retype_origin ih ⟨_,_,target,.inl eq⟩
  | convert source eq target ih _ _ =>
    exact retype_origin ih ⟨_,_,target,.inr eq⟩

theorem sort_origin_iff {Γ : Ctx n} : HasD u Γ (.univ k l) T ↔
    l.Scoped u ∧ Preservation.Steps (Retype u Γ) (.univ .relevant (.next l)) T := by
  constructor
  · exact origin
  · rintro ⟨scope,path⟩
    have follow {S R} (steps : Preservation.Steps (Retype u Γ) S R) :
        HasD u Γ (.univ k l) S → HasD u Γ (.univ k l) R := by
      induction steps with
      | refl => exact id
      | next e _ ih =>
        obtain ⟨_,_,target,core | contextual⟩ := e
        · exact fun t => ih (.coreConvert t core target)
        · exact fun t => ih (.convert t contextual target)
    exact follow path (.sort scope)

def HasHead (k : Kind) (a : Tm n) : Prop := ∃ l, Equal a (.univ k l)

private theorem lam_stays (s : PiEquality.Steps a b) :
    ∀ X x, a = .lam X x → ∃ Y y, b = .lam Y y := by
  induction s with
  | refl => exact fun X x h => ⟨X,x,h⟩
  | cons e _ ih => rintro X x rfl; cases e with | lam _ _ => exact ih _ _ rfl

private theorem univ_stays (s : PiEquality.Steps a b) :
    ∀ k l, a = .univ k l → ∃ l', b = .univ k l' := by
  induction s with
  | refl => exact fun _ l h => ⟨l,h⟩
  | cons e _ ih => rintro k l rfl; cases e with | univ _ => exact ih _ _ rfl

private theorem lam_not_head {X : Tm n} {x : Tm (n+1)} : ¬ HasHead k (.lam X x) := by
  rintro ⟨_,eq⟩
  obtain ⟨_,left,right⟩ := PiEquality.equal_join eq
  obtain ⟨_,_,e⟩ := lam_stays left _ _ rfl
  obtain ⟨_,f⟩ := univ_stays right _ _ rfl
  cases e.symm.trans f

private theorem core_preserves (e : Equal a b) : HasHead k a ↔ HasHead k b :=
  ⟨fun ⟨l,p⟩ => ⟨l,e.symm.trans p⟩,fun ⟨l,p⟩ => ⟨l,e.trans p⟩⟩

-- A counterexample must supply a specific typed edge of one of these three
-- forms. Intermediate strict/eta conversions remain legal in all premises.
inductive Critical (u : Nat) (Γ : Ctx n) (k : Kind) : Tm n → Tm n → Prop where
  | strict : HasD u Γ P (.univ .strict l) → HasD u Γ a P → HasD u Γ b P →
      (¬ (HasHead k a ↔ HasHead k b)) → Critical u Γ k a b
  | eta : HasD u Γ f (.pi A B) → HasD u Γ (.pi A B) (.univ h l) →
      HasD u Γ (.lam A (FunctionEta.freshApp f)) (.pi A B) → HasHead k f →
      Critical u Γ k f (.lam A (FunctionEta.freshApp f))
  | app : EqD u Γ f g (.pi A B) → EqD u Γ a b A →
      HasD u Γ (.app f a) (plug a B) → HasD u Γ (.app g b) (plug a B) →
      (¬ (HasHead k (.app f a) ↔ HasHead k (.app g b))) → Critical u Γ k (.app f a) (.app g b)

-- The selected edge remains connected on both sides, at the type where
-- the original comparison took place. The primitive edge may be reversed.
def Cut (u : Nat) (Γ : Ctx n) (k : Kind) (a b T : Tm n) : Prop :=
  ∃ x y, EqD u Γ a x T ∧ EqD u Γ x y T ∧ EqD u Γ y b T ∧
    (Critical u Γ k x y ∨ Critical u Γ k y x)

private theorem here (h : EqD u Γ a b T) (c : Critical u Γ k a b) : Cut u Γ k a b T := by
  obtain ⟨l,r⟩ := typed_sides h
  exact ⟨a,b,.coreEq l l (.beta .refl),h,.coreEq r r (.beta .refl),.inl c⟩

private def Analyze (u : Nat) (Γ : Ctx n) (k : Kind) : Claim n → Prop
  | .typing _ _ => True
  | .conversion a b T => (HasHead k a ↔ HasHead k b) ∨ Cut u Γ k a b T

private theorem primitive (h : EqD u Γ a b T)
    (critical : (¬ (HasHead k a ↔ HasHead k b)) → Critical u Γ k a b) :
    Analyze u Γ k (.conversion a b T) := by
  by_cases same : HasHead k a ↔ HasHead k b
  · exact .inl same
  · exact .inr (here h (critical same))

private theorem analyze (h : Derivation u Γ c) (k : Kind) : Analyze u Γ k c := by
  classical
  induction h with
  | var | sort | pi | lam | app | coreConvert | convert => trivial
  | coreEq _ _ e _ _ => exact .inl (core_preserves e)
  | strict s a b _ _ _ =>
    exact primitive (.strict s a b) (.strict s a b)
  | eta f t e _ _ _ =>
    apply primitive (.eta f t e)
    intro different
    apply Critical.eta f t e
    apply Classical.byContradiction
    intro missing
    exact different ⟨fun x => False.elim (missing x),fun x => False.elim (lam_not_head x)⟩
  | lambdaEq => exact .inl ⟨fun x => False.elim (lam_not_head x),fun x => False.elim (lam_not_head x)⟩
  | appEq f a l r _ _ _ _ =>
    exact primitive (.appEq f a l r) (.app f a l r)
  | symm _ ih =>
    rcases ih with h|⟨x,y,ax,xy,yb,edge⟩
    · exact .inl h.symm
    · exact .inr ⟨y,x,.symm yb,.symm xy,.symm ax,edge.symm⟩
  | trans p q ih jh =>
    rcases ih with h|⟨x,y,ax,xy,yb,edge⟩
    · rcases jh with j|⟨x,y,bx,xy,yc,edge⟩
      · exact .inl (h.trans j)
      · exact .inr ⟨x,y,.trans p bx,xy,yc,edge⟩
    · exact .inr ⟨x,y,ax,xy,.trans yb q,edge⟩
  | atType _ e t ih _ =>
    rcases ih with h|⟨x,y,ax,xy,yb,edge⟩
    · exact .inl h
    · exact .inr ⟨x,y,.atType ax e t,.atType xy e t,.atType yb e t,edge⟩
  | transportEq _ e t ih _ _ =>
    rcases ih with h|⟨x,y,ax,xy,yb,edge⟩
    · exact .inl h
    · exact .inr ⟨x,y,.transportEq ax e t,.transportEq xy e t,.transportEq yb e t,edge⟩

theorem cross_kind_iff_cut {Γ : Ctx n} :
    EqD u Γ (.univ .strict l) (.univ .relevant q) T ↔
    Cut u Γ .strict (.univ .strict l) (.univ .relevant q) T := by
  constructor
  · intro h
    rcases analyze h .strict with agree|cut
    · obtain ⟨_,e⟩ := agree.mp ⟨l,.beta .refl⟩
      cases (PiEquality.univ_injective e).1
    · exact cut
  · rintro ⟨_,_,before,edge,after,_⟩
    exact .trans before (.trans edge after)

-- Identifying a relevant universe with a strict one at a universe type
-- identifies every pair of inhabitants of every type in the relevant universe.
theorem collapse_inhabitants {Γ : Ctx n}
    (eq : EqD u Γ (.univ .strict s) (.univ .relevant l) (.univ h q))
    (ty : HasD u Γ A (.univ .relevant l)) (a : HasD u Γ x A) (b : HasD u Γ y A) : EqD u Γ x y A :=
  .strict (.convert ty (.symm eq) (typed_sides eq).1) a b

def genericPair (Γ : Ctx n) (l : Level) : Ctx (n+3) :=
  .ext (.ext (.ext Γ (.univ .relevant l)) (.var 0)) (.var 1)

-- This consequence of collapse has no premise about source variables being
-- distinct in the contextual calculus. The three added variables are A,x,y.
theorem collapse_generic {Γ : Ctx n}
    (eq : EqD u Γ (.univ .strict s) (.univ .relevant l) (.univ h q)) :
    EqD u (genericPair Γ l) (.var 1) (.var 0) (.var 2) := by
  have first := weaken_conversion eq (.univ .relevant l)
  have second := weaken_conversion first (.var 0)
  have third := weaken_conversion second (.var 1)
  exact collapse_inhabitants third (.var 2) (.var 1) (.var 0)

def AllIrrelevant (u : Nat) (l : Level) : Prop := ∀ {n} {Γ : Ctx n} {A x y},
  HasD u Γ A (.univ .relevant l) → HasD u Γ x A → HasD u Γ y A → EqD u Γ x y A

-- A single equality of the generic variables characterizes uniform proof
-- irrelevance at the level. Typed substitution supplies the forward direction.
theorem generic_iff_all :
    EqD u (genericPair .empty l) (.var 1) (.var 0) (.var 2) ↔ AllIrrelevant u l := by
  constructor
  · intro pair n Γ A x y ty hx hy
    let σ : Sub 3 n := Fin.cases y (Fin.cases x (Fin.cases A Fin.elim0))
    have env : Environment u (genericPair .empty l) Γ σ := by
      intro i
      exact Fin.cases hy (Fin.cases hx (Fin.cases ty (fun i => i.elim0))) i
    exact substitute pair σ Γ env
  · intro all
    exact all (.var 2) (.var 1) (.var 0)

-- Two steps up the hierarchy the same witness can instantiate A with a
-- universe, and x and y with the two differently relevant smaller universes.
theorem generic_collapses_lower (valid : l.Scoped u)
    (pair : EqD u (genericPair .empty (.next (.next l))) (.var 1) (.var 0) (.var 2)) (Γ : Ctx n) :
    EqD u Γ (.univ .strict l) (.univ .relevant l) (.univ .relevant (.next l)) :=
  generic_iff_all.mp pair (.sort (k := .relevant) (l := .next l) valid) (.sort valid) (.sort valid)

-- An untyped relation cannot both validate all contextual equalities and
-- separate the universe kinds if it is closed under arbitrary raw
-- substitution. Use x=y in a well-formed strict context, then replace these
-- distinct variables with any two raw terms. Typed substitutions forbid
-- exactly the step that would make this argument about the actual calculus.
theorem raw_substitution_collapses
    (R : {n : Nat} → Tm n → Tm n → Prop)
    (valid : ∀ {m} {Γ : Ctx m} {a b T}, Formed u Γ → EqD u Γ a b T → R a b)
    (substable : ∀ {m n} {a b : Tm m}, R a b → (σ : Sub m n) → R (sub σ a) (sub σ b))
    (a b : Tm n) : R a b := by
  let Γ : Ctx 3 := .ext (.ext (.ext .empty (.univ .strict (.lit 0))) (.var 0)) (.var 1)
  have formed : Formed u Γ := .ext (.ext (.ext .empty (.sort trivial)) (.var 0)) (.var 1)
  have eq : EqD u Γ (.var 1) (.var 0) (.var 2) := .strict (.var 2) (.var 1) (.var 0)
  let σ : Sub 3 n := Fin.cases b (Fin.cases a (fun _ => .univ .relevant (.lit 0)))
  exact substable (valid formed eq) σ

#print axioms sort_origin_iff
#print axioms cross_kind_iff_cut
#print axioms collapse_inhabitants
#print axioms collapse_generic
#print axioms generic_iff_all
#print axioms generic_collapses_lower
#print axioms raw_substitution_collapses
end Omega.FormationTyping.UniverseSeparation
