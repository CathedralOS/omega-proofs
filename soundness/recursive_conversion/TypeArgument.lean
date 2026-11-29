import RecursiveDecision
import ParallelPreservation
import DependentPiInversion
import NeutralOrigin

namespace Omega.FormationTyping.TypeArgument
open Omega.Dependent Omega.IndexTyping Declarative RecursiveDecision DependentPiInversion

-- Independent successful fuel budgets expose exactly the same term.
theorem head_deterministic {t h j : Tm n} (p : Head.run b t xs = some (h,r))
    (q : Head.run c t xs = some (j,s)) : h = j := by
  induction b generalizing t xs c with
  | zero =>
    cases c <;> unfold Head.run at p q <;>
      cases hc : Head.contract (Head.focus t xs).1 (Head.focus t xs).2 <;> simp only [hc] at p q
    all_goals first | contradiction | exact (Prod.mk.inj (Option.some.inj p)).1.symm.trans (Prod.mk.inj (Option.some.inj q)).1
  | succ b ih =>
    cases c <;> unfold Head.run at p q <;>
      cases hc : Head.contract (Head.focus t xs).1 (Head.focus t xs).2 <;> simp only [hc] at p q
    all_goals first | contradiction | exact ih p q | exact (Prod.mk.inj (Option.some.inj p)).1.symm.trans (Prod.mk.inj (Option.some.inj q)).1


private theorem no_strict_sort (formed : Formed u Γ) (s : Derives u Γ T (.univ .strict q))
    (expose : Head.run f T [] = some (.univ k l,r)) : False := by
  have value := head_preserves formed s expose
  have ty := type_unique (Derives.sort (k := k) (value.scope formed.scope).1) value
  exact Kind.noConfusion (PiEquality.univ_injective ty).1

private theorem pi_after_heads (tree : Trace u Γ (.pi A B) j T) (inside : tree.recorded false = true)
    (sort : Head.run f T [] = some (.univ k l,r)) : .pi A B = j := by
  cases tree with
  | strict | heads => contradiction
  | identical e => exact e
  | etaRight e _ _ => cases head_deterministic sort e

-- A Pi is a rigid type-valued argument. If its actual comparison accepts,
-- the right argument reduces to the very same syntax, including both binders.
theorem recorded_pi (formed : Formed u Γ) (tree : Trace u Γ a b T) (start : tree.recorded true = true)
    (sort : Head.run f T [] = some (.univ k l,r)) (expose : Head.run c a [] = some (.pi A B,s)) :
    Equal a b ∧ ∃ c' s', Head.run c' b [] = some (.pi A B,s') := by
  cases tree with
  | strict h => exact False.elim (no_strict_sort formed h sort)
  | identical e => exact ⟨e ▸ .beta .refl,_,_,e ▸ expose⟩
  | «variable» | application | bothLambda | etaLeft | etaRight => contradiction
  | heads lh rh child =>
    have same := head_deterministic lh expose
    subst_vars
    have eq := pi_after_heads child start sort
    subst_vars
    exact ⟨(.beta (ParamAgreement.run_compatible lh) : Equal _ _).trans
      (.beta (ParamAgreement.run_compatible rh).symm),_,_,rh⟩

theorem run_type_argument (formed : Formed u Γ)
    (ok : run u steps inferDepth depth Γ a b T fuel = some (true,left))
    (sort : Head.run f T [] = some (.univ k l,r)) (expose : Head.run c a [] = some (.pi A B,s)) :
    Equal a b ∧ ∃ c' s', Head.run c' b [] = some (.pi A B,s') :=
  recorded_pi formed (run_trace formed ok) (run_recorded formed ok) sort expose

private theorem neutral_reduces (p : PiEquality.Parallel a b) (h : NeutralOrigin.Neutral a) :
    NeutralOrigin.Neutral b := by
  induction p with
  | var i => exact .var i
  | app _ _ ih _ => cases h with | app fn => exact .app (ih fn)
  | contract => cases h with | app fn => cases fn
  | _ => cases h

private inductive OtherHead : Tm n → Prop where
  | neutral : NeutralOrigin.Neutral t → OtherHead t
  | sort : OtherHead (.univ k l)
  | lambda : OtherHead (.lam A B)

private theorem other_reduces (p : PiEquality.Parallel a b) (h : OtherHead a) : OtherHead b := by
  cases h with
  | neutral n => exact .neutral (neutral_reduces p n)
  | sort => cases p; exact .sort
  | lambda => cases p; exact .lambda

private theorem no_other_pi {A : Tm n} {B : Tm (n+1)} (h : OtherHead q) (e : Equal q (.pi A B)) : False := by
  obtain ⟨q',left,right⟩ := PiEquality.equal_join e
  have yes {p q : Tm n} (s : PiEquality.Steps p q) : ∀ {A B}, p = .pi A B → ∃ C D, q = .pi C D := by
    induction s with
    | refl => intro A B eq; exact ⟨A,B,eq⟩
    | cons step _ ih => intro A B eq; subst_vars; cases step; exact ih rfl
  have no {p q : Tm n} (s : PiEquality.Steps p q) : OtherHead p → OtherHead q := by
    induction s with
    | refl => exact id
    | cons step _ ih => exact fun h => ih (other_reduces step h)
  obtain ⟨C,D,rfl⟩ := yes right rfl
  cases no left h with | neutral n => cases n

private theorem exposed_pi (formed : Formed u Γ) (ta : Derives u Γ a T)
    (lh : Head.run fuel a [] = some (h,mid)) (pi : Equal a (.pi A B)) : ∃ C D, h = .pi C D := by
  have atHead := (Equal.beta (ParamAgreement.run_compatible lh).symm).trans pi
  cases h with
  | var i => exact False.elim (no_other_pi (.neutral (.var i)) atHead)
  | univ => exact False.elim (no_other_pi .sort atHead)
  | lam => exact False.elim (no_other_pi .lambda atHead)
  | app => exact False.elim (no_other_pi (.neutral (NeutralOrigin.normalized_application formed ta lh)) atHead)
  | pi => exact ⟨_,_,rfl⟩

-- The accepted comparator has already exposed the argument head when its
-- fast equality check missed. Ordinary confluence rules out every other
-- typed weak-head normal form. A new normalization budget is unnecessary.
theorem prior_type_equal (formed : Formed u Γ) (ta : Derives u Γ a T)
    (tree : Trace u Γ a b T) (start : tree.recorded true = true)
    (sort : Head.run f T [] = some (.univ k l,r)) (pi : Equal a (.pi A B)) : Equal a b := by
  cases tree with
  | strict h => exact False.elim (no_strict_sort formed h sort)
  | identical e => exact e ▸ .beta .refl
  | «variable» | application | bothLambda | etaLeft | etaRight => contradiction
  | heads lh rh child =>
    obtain ⟨C,D,rfl⟩ := exposed_pi formed ta lh pi
    have eq := pi_after_heads child start sort
    subst_vars
    exact (.beta (ParamAgreement.run_compatible lh) : Equal _ _).trans (.beta (ParamAgreement.run_compatible rh).symm)

-- Closing a type-valued binder may be the only reason an application of
-- a common variable now has a function type. Its earlier argument trace
-- supplies the two Pi components even if the generic variable is stuck.
theorem argument_components (formed : Formed u Γ) (ta : Derives u Γ a T)
    (tree : Trace u Γ a b T) (recorded : tree.recorded true = true)
    (sort : Head.run f T [] = some (.univ k l,r))
    (left : Equal a (.pi A B)) (right : Equal b (.pi C D)) : Equal A C ∧ Equal B D :=
  PiEquality.pi_injective (left.symm.trans ((prior_type_equal formed ta tree recorded sort left).trans right))

private theorem function_head (formed : Formed u Γ) (typed : Derives u Γ t (.pi A B))
    (norm : Head.run fuel t [] = some (h,r)) (other : nonLambda h = true) : NeutralOrigin.Neutral h := by
  have fn := head_preserves formed typed norm
  cases h with
  | var => exact .var _
  | app => exact NeutralOrigin.normalized_application formed typed norm
  | lam => contradiction
  | univ => exact False.elim (no_other_pi .sort (type_unique (.sort (fn.scope formed.scope).1) fn))
  | pi =>
    obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts fn
    exact False.elim (no_other_pi .sort (type_unique (.pi dom cod) fn))

private theorem never_pi {Γ : Ctx n} (formed : Formed u Γ) (typed : Derives u Γ t (.pi A B))
    (norm : Head.run fuel t [] = some (h,r)) (other : nonLambda h = true)
    (xs : List (Tm _)) (pi : Equal (xs.foldl Tm.app t) (.pi C D)) : False := by
  have same : Equal (xs.foldl Tm.app t) (xs.foldl Tm.app h) := by
    have lift (args : List (Tm n)) {v w : Tm n} (e : Equal v w) :
        Equal (args.foldl Tm.app v) (args.foldl Tm.app w) := by
      induction args generalizing v w with
      | nil => exact e
      | cons x _ ih => exact ih (.app e (.beta .refl))
    exact lift _ (.beta (ParamAgreement.run_compatible norm))
  have rigid (args : List (Tm n)) {v : Tm n} (head : NeutralOrigin.Neutral v) :
      NeutralOrigin.Neutral (args.foldl Tm.app v) := by
    induction args generalizing v with
    | nil => exact head
    | cons x _ ih => exact ih (.app head)
  exact no_other_pi (.neutral (rigid _ (function_head formed typed norm other))) (same.symm.trans pi)

private def directEta : Trace u Γ a b T → Bool
  | .etaLeft .. | .etaRight .. => true
  | _ => false

def oneEta : Trace u Γ a b T → Bool
  | .heads _ _ child => directEta child
  | _ => false

-- Source matching opens two lambdas together and uses one-sided eta only
-- when the opposite head is not a lambda. A non-lambda function in this
-- fragment stays neutral under an arbitrary list of ambient arguments.
theorem family_head_not_eta {Γ : Ctx n} (formed : Formed u Γ)
    (fa : Derives u Γ a (.pi L M)) (fb : Derives u Γ b (.pi R S))
    (tree : Trace u Γ a b T) (recorded : tree.recorded true = true)
    (xs ys : List (Tm n)) (left : Equal (xs.foldl Tm.app a) (.pi A B))
    (right : Equal (ys.foldl Tm.app b) (.pi C D)) : oneEta tree = false := by
  cases tree with
  | heads lh rh child =>
    change child.recorded false = true at recorded
    cases child with
    | etaLeft =>
      exact False.elim (never_pi formed fb rh (Bool.and_eq_true_iff.mp recorded).1 ys right)
    | etaRight =>
      exact False.elim (never_pi formed fa lh (Bool.and_eq_true_iff.mp recorded).1 xs left)
    | _ => rfl
  | _ => rfl

private theorem same_sort (formed : Formed u Γ) (e : Equal L R) (s : Derives u Γ L (.univ k l))
    (sr : Sorted u Γ R) : Derives u Γ R (.univ k l) := by
  obtain ⟨_,_,r⟩ := sr
  obtain ⟨_,_,univ⟩ := regularity formed s
  exact .convert r (ParallelPreservation.equal_agree e formed s r).symm univ

theorem strict_cannot_return_type {Γ : Ctx n} (formed : Formed u Γ) (xs : List (Tm n))
    (typed : Derives u Γ a T) (strict : Derives u Γ T (.univ .strict z))
    (value : Derives u Γ (xs.foldl Tm.app a) (.univ k l)) : False := by
  induction xs generalizing a T z with
  | nil =>
    have sort : Derives u Γ (.univ k l) (.univ .relevant (.next l)) := .sort (value.scope formed.scope).2
    exact Kind.noConfusion (ParallelPreservation.sort_kind formed (type_unique typed value) strict sort)
  | cons x rest ih =>
    obtain ⟨_,applied⟩ := NeutralOrigin.typable_prefix rest (.app a x) ⟨_,value⟩
    obtain ⟨_,_,fn,arg,_⟩ := NeutralOrigin.application_inputs applied
    have piSort := same_sort formed (type_unique typed fn) strict (regularity formed fn)
    obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts piSort
    have kind := (PiEquality.univ_injective (type_unique (.pi dom cod) piSort)).1
    rw [kind] at cod
    exact ih (.app fn arg) (applied_family cod arg) value

-- The surviving non-ordinary case compares the two lambda bodies at one
-- fresh variable. This retains the checked domain, codomain and exact child,
-- including its recursive-dispatch invariant.
inductive Bodies : Trace u Γ a b T → Prop where
  | compared {Γ : Ctx n} {a b T : Tm n} {A D E : Tm n} {B v w : Tm (n+1)}
      {tree : Trace u (.ext Γ A) v w B}
      {lh : Head.run f a [] = some (.lam D v,mid)} {rh : Head.run mid b [] = some (.lam E w,left)}
      {atPi : Head.run g T [] = some (.pi A B,r)} {sort : Sorted u Γ T} :
      tree.recorded true = true → Bodies (.heads lh rh (.bothLambda atPi sort tree))

theorem producer_origin {Γ : Ctx n} (formed : Formed u Γ)
    (ta : Derives u Γ a T) (fa : Derives u Γ a (.pi P Q)) (fb : Derives u Γ b (.pi R S))
    (tree : Trace u Γ a b T) (recorded : tree.recorded true = true)
    (xs ys : List (Tm n)) (result : Derives u Γ (xs.foldl Tm.app a) (.univ k l))
    (left : Equal (xs.foldl Tm.app a) (.pi A B)) (right : Equal (ys.foldl Tm.app b) (.pi C D)) :
    Equal a b ∨ Bodies tree := by
  cases tree with
  | strict h => exact False.elim (strict_cannot_return_type formed xs ta h result)
  | identical e => exact .inl (e ▸ .beta .refl)
  | heads lh rh sub =>
    change sub.recorded false = true at recorded
    cases sub with
    | heads | strict => contradiction
    | identical e =>
      cases e
      exact .inl ((Equal.beta (ParamAgreement.run_compatible lh)).trans (.beta (ParamAgreement.run_compatible rh).symm))
    | «variable» => exact False.elim (never_pi formed fa lh rfl xs left)
    | application => exact False.elim (never_pi formed fa lh rfl xs left)
    | etaLeft => exact False.elim (never_pi formed fb rh (Bool.and_eq_true_iff.mp recorded).1 ys right)
    | etaRight => exact False.elim (never_pi formed fa lh (Bool.and_eq_true_iff.mp recorded).1 xs left)
    | bothLambda => exact .inr (.compared recorded)
  | «variable» | application | bothLambda | etaLeft | etaRight => contradiction

-- The next step of the dependent application fold needs both codomains
-- at one universe and their conversion under the left binder.
theorem product_parts (formed : Formed u Γ) (left : Sorted u Γ (.pi A B))
    (right : Sorted u Γ (.pi C D)) (domains : Equal A C) (codomains : Equal B D) :
    (∃ kd i, EqD u Γ A C (.univ kd i)) ∧
    (∃ kc j, Derives u (.ext Γ A) B (.univ kc j) ∧ Derives u (.ext Γ C) D (.univ kc j) ∧
      EqD u (.ext Γ A) B D (.univ kc j)) := by
  obtain ⟨_,_,p⟩ := left
  obtain ⟨_,_,q⟩ := right
  obtain ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩ := pi_parts p
  obtain ⟨⟨_,_,c⟩,⟨_,_,d⟩⟩ := pi_parts q
  have c' := same_sort formed domains a ⟨_,_,c⟩
  have d' := ParallelPreservation.moveBinder c domains.symm d
  have atLeft := same_sort (.ext formed a) codomains b ⟨_,_,d'⟩
  exact ⟨⟨_,_,.coreEq (DependentRules.of_typing a) (DependentRules.of_typing c') domains⟩,
    ⟨_,_,b,ParallelPreservation.moveBinder a domains atLeft,
      .coreEq (DependentRules.of_typing b) (DependentRules.of_typing atLeft) codomains⟩⟩

structure Formation (u : Nat) (Γ : Ctx n) (kd : Kind) (i : Level) (kc : Kind) (j : Level)
    (A : Tm n) (B : Tm (n+1)) : Prop where
  domain : Derives u Γ A (.univ kd i)
  codomain : Derives u (.ext Γ A) B (.univ kc j)

private theorem Formation.contextual (p : Formation u Γ kd i kc j A B) :
    PiForm u Γ (.univ kd i) (.univ kc j) A B :=
  ⟨DependentRules.of_typing p.domain,DependentRules.of_typing p.codomain⟩

private theorem Formation.to_equal (p : Formation u Γ kd i kc j A B) (formed : Formed u Γ)
    (sorted : Sorted u Γ (.pi C D)) (e : Equal (.pi A B) (.pi C D)) : Formation u Γ kd i kc j C D := by
  obtain ⟨_,_,pi⟩ := sorted
  obtain ⟨⟨_,_,c⟩,⟨_,_,d⟩⟩ := pi_parts pi
  obtain ⟨domain,codomain⟩ := PiEquality.pi_injective e
  have dl := ParallelPreservation.moveBinder c domain.symm d
  have same := same_sort (.ext formed p.domain) codomain p.codomain ⟨_,_,dl⟩
  exact ⟨same_sort formed domain p.domain ⟨_,_,c⟩,ParallelPreservation.moveBinder p.domain domain same⟩

private theorem Formation.at_argument {Γ : Ctx n} (form : Formation u (.ext Γ P) kd i kc j A B)
    (x : Derives u Γ t P) : Formation u Γ kd i kc j (plug t A) (sub (upS (one t)) B) := by
  have env : ∀ z, Derives u Γ (one t z) (sub (one t) ((Ctx.ext Γ P).get z)) := by
    apply Fin.cases
    · change Derives u Γ t (plug t (wk P))
      rwa [plug_wk]
    · intro z
      change Derives u Γ (.var z) (plug t (wk (Γ.get z)))
      rw [plug_wk]; exact .var z
  exact ⟨applied_family form.domain x,Declarative.substitute form.codomain (upS (one t)) _
    (Declarative.under_substitution env A)⟩

abbrev Required (u : Nat) (Γ : Ctx n) (A : Tm n) (B : Tm (n+1)) (C : Tm n) (D : Tm (n+1)) :=
  (∃ kd i, EqD u Γ A C (.univ kd i)) ∧
  (∃ kc j, Derives u (.ext Γ A) B (.univ kc j) ∧ Derives u (.ext Γ C) D (.univ kc j) ∧
    EqD u (.ext Γ A) B D (.univ kc j))

-- The two native function types may reach their supplied Pis by unrelated
-- beta and universe conversions. Align both with the instantiated common
-- family, then apply index congruence at its checked domain and codomain.
theorem indexed_family (formed : Formed u Γ) (parameter : Derives u Γ P (.univ kp p))
    (form : Formation u (.ext Γ P) kd i kc j A B) (x : Derives u Γ a P) (y : Derives u Γ b P)
    (xy : EqD u Γ a b P) (ls : Sorted u Γ (.pi L M)) (rs : Sorted u Γ (.pi R S))
    (left : Equal (plug a (.pi A B)) (.pi L M)) (right : Equal (plug b (.pi A B)) (.pi R S)) :
    Required u Γ L M R S := by
  have lx := form.at_argument x
  have ry := form.at_argument y
  have l := lx.to_equal formed ls left
  have r := ry.to_equal formed rs right
  have ctx := Formed.ext formed parameter
  have middle := Path.contextual (DependentRules.of_typing parameter) (DependentRules.of_typing form.domain)
    (DependentRules.of_typing form.codomain) (form.domain.scope ctx.scope).2
    (form.codomain.scope (Formed.ext ctx form.domain).scope).2 xy
  have leftPath := Path.core lx.contextual l.contextual left
  have rightPath := Path.core ry.contextual r.contextual right
  have parts := (path_invert (Path.trans (.symm leftPath) (.trans middle rightPath))).1
  exact ⟨⟨_,_,parts.domain⟩,⟨_,_,l.codomain,r.codomain,parts.codomain⟩⟩

-- A supplied family can expose a different written lambda on each side.
-- Its recorded body comparison at a universe recovers the common Pi in
-- the generic parameter context. Arbitrary correlated arguments can now
-- instantiate that Pi; no component equality is assumed at either endpoint.
private theorem same_family_at (formed : Formed u Γ) (parameter : Derives u Γ P (.univ kp p))
    (fn : Derives u Γ f (.pi P (.univ k l)))
    (lh : Head.run n₁ f [] = some (.lam H v,mid))
    (generic : Head.run n₂ v [] = some (.pi A B,r))
    (x : Derives u Γ a P) (y : Derives u Γ b P) (xy : EqD u Γ a b P)
    (ls : Sorted u Γ (.pi L M)) (rs : Sorted u Γ (.pi R S))
    (left : Equal (plug a v) (.pi L M)) (right : Equal (plug b v) (.pi R S)) :
    Required u Γ L M R S := by
  have ctx := Formed.ext formed parameter
  have vty : Derives u (.ext Γ P) v (.univ k l) := FunctionEta.body_typed formed (head_preserves formed fn lh)
  have exposed := head_preserves ctx vty generic
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts exposed
  have same := Equal.beta (ParamAgreement.run_compatible generic)
  exact indexed_family formed parameter ⟨dom,cod⟩ x y xy ls rs
    ((same.subst (one a)).symm.trans left) ((same.subst (one b)).symm.trans right)

private theorem contracted_at (p : Head.run fuel t [] = some (.lam H v,remaining)) (x : Tm _) :
    Equal (.app t x) (plug x v) :=
  (Equal.app (.beta (ParamAgreement.run_compatible p)) (.beta .refl)).trans (.beta .contract)

theorem supplied_family {Γ : Ctx n} (formed : Formed u Γ) (parameter : Derives u Γ P (.univ kp p))
    (fn : Derives u Γ f (.pi P (.univ k l))) (gn : Derives u Γ g (.pi P (.univ k l)))
    (tree : Trace u Γ f g (.pi P (.univ k l))) (valid : tree.recorded true = true)
    (lh : Head.run n₁ f [] = some (.lam H v,mid)) (generic : Head.run n₂ v [] = some (.pi A B,r))
    (x : Derives u Γ a P) (y : Derives u Γ b P) (xy : EqD u Γ a b P)
    (ls : Sorted u Γ (.pi L M)) (rs : Sorted u Γ (.pi R S))
    (left : Equal (.app f a) (.pi L M)) (right : Equal (.app g b) (.pi R S)) :
    Required u Γ L M R S := by
  have leftAt := (contracted_at lh a).symm.trans left
  apply same_family_at formed parameter fn lh generic x y xy ls rs leftAt
  obtain ordinary | bodies := producer_origin formed fn fn gn tree valid [a] [b] (Derives.app fn x) left right
  · exact (contracted_at lh b).symm.trans ((Equal.app ordinary (.beta .refl)).trans right)
  · cases bodies with
    | @compared _ _ _ _ _ _ _ _ _ _ _ P' _ _ C v' w' child hl hr atPi _ marked =>
      have sameHead := head_deterministic hl lh
      cases sameHead
      have samePi := head_deterministic atPi (show Head.run 0 (.pi P (.univ k l)) [] = some (.pi P (.univ k l),0) from rfl)
      cases samePi
      have agreement := (recorded_pi (.ext formed parameter) child marked (f := 0) (r := 0) rfl generic).1
      exact (agreement.subst (one b)).trans ((contracted_at hr b).symm.trans right)

theorem supplied_family_at_eta {Γ : Ctx n} (formed : Formed u Γ)
    (dom : Derives u Γ X (.univ kd i)) (cod : Derives u (.ext Γ X) Y (.univ kc j))
    (fn : Derives u Γ f (.pi (.pi X Y) (.univ k l))) (gn : Derives u Γ g (.pi (.pi X Y) (.univ k l)))
    (tree : Trace u Γ f g (.pi (.pi X Y) (.univ k l))) (valid : tree.recorded true = true)
    (lh : Head.run n₁ f [] = some (.lam H v,mid)) (generic : Head.run n₂ v [] = some (.pi A B,r))
    (index : Derives u Γ h (.pi X Y)) (ls : Sorted u Γ (.pi L M)) (rs : Sorted u Γ (.pi R S))
    (left : Equal (.app f h) (.pi L M)) (right : Equal (.app g (.lam X (FunctionEta.freshApp h))) (.pi R S)) :
    Required u Γ L M R S :=
  supplied_family formed (.pi dom cod) fn gn tree valid lh generic index (.lam dom cod (FunctionEta.fresh_typed index))
    (DependentRules.eta_expansion (DependentRules.of_typing index) (DependentRules.of_typing dom)
      (DependentRules.of_typing cod)) ls rs left right

theorem prior_type_transport (formed : Formed u Γ) (ta : Derives u Γ a T)
    (tree : Trace u Γ a b T) (recorded : tree.recorded true = true)
    (sort : Head.run f T [] = some (.univ k l,r))
    (left : Equal a (.pi A B)) (right : Equal b (.pi C D))
    (ls : Sorted u Γ (.pi A B)) (rs : Sorted u Γ (.pi C D)) : Required u Γ A B C D := by
  obtain ⟨d,c⟩ := argument_components formed ta tree recorded sort left right
  exact product_parts formed ls rs d c

namespace Examples
private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev ctx (k : Kind) : Ctx 4 :=
  .ext (.ext (.ext (.ext .empty (.univ k (.lit 0))) (.pi (.var 0) U)) (.var 1)) (.var 2)
private theorem formed (k : Kind) : Formed 0 (ctx k) :=
  .ext (.ext (.ext (.ext .empty (.sort trivial)) (.pi (.var 0) (.sort trivial))) (.var 1)) (.var 2)

private abbrev F (i : Fin 4) : Tm 4 := .app (.var 2) (.var i)
private abbrev field : Tm 5 := .app (.var 3) (.var 0)
private abbrev function : Tm 4 := .lam (.var 3) (.pi field (wk field))
private abbrev delayed : Tm 4 :=
  .lam (.var 3) (.app (.lam U (.var 0)) (.pi field (wk field)))
private abbrev familyType : Tm 4 := .pi (.var 3) U

private theorem fieldType : Derives 0 (.ext (ctx .strict) (.var 3)) field U :=
  .app (B := U) (.var 3) (.var 0)
private theorem sortedPi {Γ : Ctx n} {t : Tm n} (h : Derives 0 Γ t U) :
    Derives 0 Γ (.pi t (wk t)) U := by
  have h' := Derives.pi h (Declarative.rename h Fin.succ (.ext Γ t) (fun _ => rfl))
  exact .convert h' (.level (fun _ => rfl)) (.sort trivial)
private theorem functionType : Derives 0 (ctx .strict) function familyType :=
  .lam (.var 3) (.sort trivial) (sortedPi fieldType)
private theorem delayedType : Derives 0 (ctx .strict) delayed familyType :=
  .lam (.var 3) (.sort trivial)
    (.app (A := U) (B := U) (.lam (.sort trivial) (.sort trivial) (.var 0)) (sortedPi fieldType))

private theorem strictIndex (ta : Derives u Γ a A) (tb : Derives u Γ b A) (tr : Trace u Γ a b A)
    (stop : tr.immediateStrict = true) : EqD u Γ a b A := by
  cases tr with
  | strict sort => exact .strict (DependentRules.of_typing sort) (DependentRules.of_typing ta) (DependentRules.of_typing tb)
  | _ => contradiction

-- The right supplied family has an additional redex under its lambda.
-- The earlier arguments p and q are distinct proofs of a strict P. Lean
-- derives the exact native domains F p and F q and their dependent codomains.
theorem actual_transport : Required 0 (ctx .strict) (F 1) (wk (F 1)) (F 0) (wk (F 0)) := by
  have ok : run 0 20 20 4 (ctx .strict) function delayed familyType 8 = some (true,7) := by decide
  have p : run 0 20 20 4 (ctx .strict) (.var 1) (.var 0) (.var 3) 7 = some (true,7) := by decide
  have index := strictIndex (Derives.var 1) (Derives.var 0) (run_trace (formed .strict) p)
    (run_strict_immediate (formed .strict) (Derives.var 3) p)
  have a : Derives 0 (ctx .strict) (F 1) U := .app (B := U) (.var 2) (.var 1)
  have b : Derives 0 (ctx .strict) (F 0) U := .app (B := U) (.var 2) (.var 0)
  have left : Equal (.app function (.var 1)) (.pi (F 1) (wk (F 1))) := .beta .contract
  have right : Equal (.app delayed (.var 0)) (.pi (F 0) (wk (F 0))) :=
    .trans (.beta .contract) (.beta .contract)
  exact supplied_family (formed .strict) (Derives.var 3) functionType delayedType (run_trace (formed .strict) ok)
    (run_recorded (formed .strict) ok) (n₁ := 0) (mid := 0) rfl (n₂ := 0) (r := 0) rfl
    (.var 1) (.var 0) index ⟨_,_,sortedPi a⟩ ⟨_,_,sortedPi b⟩ left right

private theorem rigid_var_app {n : Nat} {t v : Tm n} (steps : PiEquality.Steps t v) :
    ∀ (h i : Fin n), t = .app (.var h) (.var i) → v = .app (.var h) (.var i) := by
  induction steps with
  | refl => exact fun _ _ e => e
  | cons step _ ih =>
    intro h i e; subst_vars
    cases step with | app a b => cases a; cases b; exact ih _ _ rfl

theorem domains_differ : ¬ Equal (F 1) (F 0) := by
  intro e
  obtain ⟨_,p,q⟩ := PiEquality.equal_join e
  have same := (rigid_var_app p _ _ rfl).symm.trans (rigid_var_app q _ _ rfl)
  have bad : (1 : Fin 4) = 0 := Tm.var.inj (Tm.app.inj same).2
  exact (by decide : (1 : Fin 4) ≠ 0) bad

private abbrev builder (i : Fin 5) : Tm 4 := .lam familyType (.app (.var 0) (.var i))
private abbrev builderType : Tm 4 := .pi familyType U

-- Both supplied functions compare successfully under a generic K. Their
-- bodies K p and K q have different rigid syntax. Supplying the same K
-- then reveals two Pis even though neither generic body exposed a Pi.
theorem later_argument_controls :
    Derives 0 (ctx .strict) (builder 2) builderType ∧ Derives 0 (ctx .strict) (builder 1) builderType ∧
    run 0 20 20 4 (ctx .strict) (builder 2) (builder 1) builderType 8 = some (true,8) ∧
    run 0 20 20 4 (ctx .relevant) (builder 2) (builder 1) builderType 8 = some (false,8) ∧
    (∀ fuel, Head.run fuel (Tm.app (.var 0) (.var 2) : Tm 5) [] = some (.app (.var 0) (.var 2),fuel)) ∧
    (¬ Equal (Tm.app (.var 0) (.var 2) : Tm 5) (.app (.var 0) (.var 1))) ∧
    Head.run 2 (.app (builder 2) function) [] = some (.pi (F 1) (wk (F 1)),0) ∧
    Head.run 2 (.app (builder 1) function) [] = some (.pi (F 0) (wk (F 0)),0) := by
  refine ⟨.lam (.pi (.var 3) (.sort trivial)) (.sort trivial) (.app (B := U) (.var 0) (.var 2)),
    .lam (.pi (.var 3) (.sort trivial)) (.sort trivial) (.app (B := U) (.var 0) (.var 1)),
    by decide,by decide,(fun fuel => NeutralOrigin.neutral_stable (.app (.var 0)) fuel),?_,rfl,rfl⟩
  intro e
  obtain ⟨_,p,q⟩ := PiEquality.equal_join e
  have same := (rigid_var_app p _ _ rfl).symm.trans (rigid_var_app q _ _ rfl)
  have bad : (2 : Fin 5) = 1 := Tm.var.inj (Tm.app.inj same).2
  exact (by decide : (2 : Fin 5) ≠ 1) bad

-- Substitution need not preserve a successful *execution*. These
-- specialized applications have convertible contextual domains, yet their
-- Pi heads have different syntax. No increase in fuel restores acceptance
-- by the projected recursive decision. A substitution theorem must carry
-- semantic evidence from the earlier comparison.
theorem specialization_loses_trace (steps inferDepth depth fuel remaining : Nat) :
    run 0 steps inferDepth depth (ctx .strict) (.app (builder 2) function)
      (.app (builder 1) function) U fuel ≠ some (true,remaining) := by
  intro ok
  have l : Head.run 2 (.app (builder 2) function) [] = some (.pi (F 1) (wk (F 1)),0) := rfl
  have r : Head.run 2 (.app (builder 1) function) [] = some (.pi (F 0) (wk (F 0)),0) := rfl
  obtain ⟨_,_,_,other⟩ := run_type_argument (formed .strict) ok (f := 0) (r := 0) rfl l
  have same := (Tm.pi.inj (head_deterministic other r)).1
  exact domains_differ (same ▸ .beta .refl)

-- The bare Trace constructors can assemble this specialization by starting
-- directly at application congruence. The source dispatcher never takes
-- that route. Its recorded invariant detects the difference.
theorem skipped_normalization :
    ∃ tree : Trace 0 (ctx .strict) (.app (builder 2) function) (.app (builder 1) function) U,
      tree.recorded true = false := by
  obtain ⟨typed,_,ok,_⟩ := later_argument_controls
  let args : Trace 0 (ctx .strict) function function familyType := .identical rfl
  let fns := run_trace (formed .strict) ok
  exact ⟨.application typed (fuel := 0) (left := 0) rfl args fns,rfl⟩

end Examples
#print axioms recorded_pi
#print axioms run_type_argument
#print axioms prior_type_equal
#print axioms argument_components
#print axioms family_head_not_eta
#print axioms strict_cannot_return_type
#print axioms producer_origin
#print axioms prior_type_transport
#print axioms supplied_family
#print axioms supplied_family_at_eta
#print axioms Examples.actual_transport
#print axioms Examples.domains_differ
#print axioms Examples.later_argument_controls
#print axioms Examples.specialization_loses_trace
#print axioms Examples.skipped_normalization
end Omega.FormationTyping.TypeArgument
