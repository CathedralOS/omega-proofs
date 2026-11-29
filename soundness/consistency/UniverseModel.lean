import PairTerms
import DependentRules

namespace Omega.Consistency
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative PiEquality

-- Realizers are actual terms, with a single reserved free symbol for the
-- interpretation of the primitive Empty type. A strict proof denotes a
-- member of its proposition's relation, not an untyped equality class.
abbrev Value := Tm 1
abbrev Rel := Value → Value → Prop
abbrev EmptyCode : Value := .var 0
def Never : Rel := fun _ _ => False
def Arrow (d : Rel) (c : Value → Rel) : Rel :=
  fun f g => ∀ x y, d x y → c x (.app f x) (.app g y)
def PairRel (d : Rel) (c : Value → Rel) : Rel := fun x y =>
  d (PairTerms.field false x) (PairTerms.field false y) ∧
  c (PairTerms.field false x) (PairTerms.field true x) (PairTerms.field true y)

def sumKind : Kind → Kind → Kind
  | .strict,.strict => .strict
  | _,_ => .relevant

theorem sumKind_strict (a b : Kind) : sumKind a b = .strict ↔ a = .strict ∧ b = .strict := by
  cases a <;> cases b <;> simp [sumKind]

def Codes (types : Value → Value → Rel → Prop) : Rel :=
  fun a b => ∃ r, types a b r

private inductive HeadTag where | symbol | sort | pi | other
  deriving DecidableEq

private def tag : Value → HeadTag
  | .var _ => .symbol
  | .univ .. => .sort
  | .pi .. => .pi
  | _ => .other

private theorem rigid {t q : Value} (s : Steps t q) (h : tag t ≠ .other) : tag t = tag q := by
  induction s with
  | refl => rfl
  | @cons a b _ p _ ih =>
    have next : tag a = tag b := by
      cases p <;> first | (exact False.elim (h rfl)) | rfl
    exact next.trans (ih (next ▸ h))

private theorem separate {t q : Value} (ht : tag t ≠ .other) (hq : tag q ≠ .other) (e : Equal t q) :
    tag t = tag q := by
  obtain ⟨_,p,q⟩ := equal_join e
  exact (rigid p ht).trans (rigid q hq).symm

theorem no_sort_empty {k l} : ¬ Equal (Tm.univ k l : Value) EmptyCode := by
  intro e
  exact HeadTag.noConfusion (separate (by intro h; cases h) (by intro h; cases h) e)

theorem no_pi_empty {A B} : ¬ Equal (Tm.pi A B : Value) EmptyCode := by
  intro e
  exact HeadTag.noConfusion (separate (by intro h; cases h) (by intro h; cases h) e)

theorem no_sort_pi {k l A B} : ¬ Equal (Tm.univ k l : Value) (.pi A B) := by
  intro e
  exact HeadTag.noConfusion (separate (by intro h; cases h) (by intro h; cases h) e)

structure PER (r : Rel) : Prop where
  flip : ∀ {x y}, r x y → r y x
  chain : ∀ {x y z}, r x y → r y z → r x z
  respects : ∀ {x y x' y'}, r x y → Equal x x' → Equal y y' → r x' y'

theorem PER.left (p : PER r) (h : r x y) : r x x := p.chain h (p.flip h)
theorem PER.right (p : PER r) (h : r x y) : r y y := p.chain (p.flip h) h

def Irrelevant (r : Rel) := ∀ {x y}, r x x → r y y → r x y

-- The consistency interpretation needs an empty type. The shape interpretation
-- needs opaque inhabitants for open bindings. Only their atoms differ.
class World where
  openTerms : Bool

instance closedWorld : World := ⟨false⟩

inductive Spine : Value → Prop where
  | symbol : Spine EmptyCode
  | app : Spine f → Spine (.app f a)

def NeutralValue (t : Value) := ∃ v, Equal t v ∧ Spine v

theorem NeutralValue.applied (h : NeutralValue f) (x : Value) : NeutralValue (.app f x) := by
  obtain ⟨g,e,sp⟩ := h
  exact ⟨.app g x,.app e (.beta .refl),.app sp⟩

private theorem spine_reduces (h : Spine t) (e : Parallel t v) : Spine v := by
  induction h generalizing v with
  | symbol => cases e; exact .symbol
  | app inner ih =>
    cases e with
    | app f _ => exact .app (ih f)
    | contract => cases inner

private theorem spine_steps (h : Spine t) (e : Steps t v) : Spine v := by
  induction e with
  | refl => exact h
  | cons one _ ih => exact ih (spine_reduces h one)

private theorem neutral_not_sort : ¬ NeutralValue (.univ k l) := by
  rintro ⟨v,e,sp⟩
  obtain ⟨q,a,b⟩ := equal_join e
  have eq := rigid a (by intro bad; cases bad)
  cases spine_steps sp b <;> cases eq

private theorem neutral_not_pi : ¬ NeutralValue (.pi A B) := by
  rintro ⟨v,e,sp⟩
  obtain ⟨q,a,b⟩ := equal_join e
  have eq := rigid a (by intro bad; cases bad)
  cases spine_steps sp b <;> cases eq

private theorem neutral_not_sum : ¬ NeutralValue (PairTerms.sum A B) := by
  rintro ⟨v,e,sp⟩
  obtain ⟨q,p,r⟩ := equal_join e
  obtain ⟨_,_,_,rfl⟩ := PairTerms.sum_reduct p
  cases spine_steps sp r with | app f => cases f

def World.accepts (w : World) (k : Kind) := if w.openTerms then True else k = .strict
def World.atom (w : World) (t : Value) := if w.openTerms then NeutralValue t else Equal t EmptyCode
def World.decoded (w : World) : Rel := if w.openTerms then fun _ _ => True else Never

theorem World.move (w : World) (h : w.atom a) (e : Equal a b) : w.atom b := by
  cases w with | mk flag =>
    cases flag with
    | false => exact e.symm.trans h
    | true => obtain ⟨v,j,sp⟩ := h; exact ⟨v,e.symm.trans j,sp⟩

theorem World.noSort (w : World) : ¬ w.atom (.univ k l) := by
  cases w with | mk flag => cases flag <;> first | exact no_sort_empty | exact neutral_not_sort

theorem World.noPi (w : World) : ¬ w.atom (.pi A B) := by
  cases w with | mk flag => cases flag <;> first | exact no_pi_empty | exact neutral_not_pi

theorem World.noSum (w : World) : ¬ w.atom (PairTerms.sum A B) := by
  cases w with | mk flag =>
    cases flag with
    | false => exact fun e => neutral_not_sum ⟨_,e,.symbol⟩
    | true => exact neutral_not_sum

theorem World.per (w : World) : PER w.decoded := by
  cases w with | mk flag =>
    cases flag with
    | false => exact ⟨False.elim,False.elim,False.elim⟩
    | true => exact ⟨fun _ => trivial,fun _ _ => trivial,fun _ _ _ => trivial⟩

theorem World.irrelevant (w : World) : Irrelevant w.decoded := by
  cases w with | mk flag =>
    cases flag with
    | false => exact fun h => False.elim h
    | true => exact fun _ _ => trivial

section
variable [w : World]

private theorem atom_sort (a : w.atom t) (e : Equal t (.univ k l)) : False := w.noSort (w.move a e)
private theorem atom_pi (a : w.atom t) (e : Equal t (.pi A B)) : False := w.noPi (w.move a e)

-- The binary type judgment records both codes' Pi shapes. Equality of
-- decoded function spaces alone need not identify their argument types.
inductive Layer (ρ : Nat → Nat) (rank : Nat) (below : (i : Nat) → i < rank → Kind → Rel) :
    Kind → Value → Value → Rel → Prop where
  | atom : w.accepts k → w.atom t → w.atom s → Layer ρ rank below k t s w.decoded
  | univ : Equal t (.univ k l) → Equal s (.univ k l) → (h : denote ρ l < rank) →
      Layer ρ rank below .relevant t s (below (denote ρ l) h k)
  | pi : Equal t (.pi A B) → Equal s (.pi C D) → Layer ρ rank below ka A C d →
      (∀ x y, d x y → Layer ρ rank below kb (plug x B) (plug y D) (c x)) →
      (∀ x y, d x y → c x = c y) →
      Layer ρ rank below kb t s (Arrow d c)

  | sigma : k = sumKind ka kb → Equal t (PairTerms.sum A B) → Equal s (PairTerms.sum C D) →
      Layer ρ rank below ka A C d →
      (∀ x y, d x y → Layer ρ rank below kb (plug x B) (plug y D) (c x)) →
      (∀ x y, d x y → c x = c y) →
      Layer ρ rank below k t s (PairRel d c)

def Meaning (ρ : Nat → Nat) (rank : Nat) : Kind → Value → Value → Rel → Prop :=
  Nat.strongRecOn rank fun n lower => Layer ρ n (fun i h k => Codes (lower i h k))

theorem unfold_meaning (ρ : Nat → Nat) (rank : Nat) :
    Meaning ρ rank = Layer ρ rank (fun i _ k => Codes (Meaning ρ i k)) := by
  unfold Meaning Nat.strongRecOn
  rw [WellFounded.fix_eq]

theorem unique {ρ n k a r} {a₁} (p : Meaning ρ n k a a₁ r) {m j b b₁ s}
    (q : Meaning ρ m j b b₁ s) (eq : Equal a b) : r = s := by
  rw [unfold_meaning] at p
  induction p generalizing j b b₁ s with
  | atom _ h _ =>
    rw [unfold_meaning] at q
    cases q with
    | atom => rfl
    | sigma _ rhs _ _ _ _ => exact False.elim (w.noSum (w.move h (eq.trans rhs)))
    | univ rhs _ _ => exact False.elim (atom_sort h (eq.trans rhs))
    | pi rhs _ _ _ _ => exact False.elim (atom_pi h (eq.trans rhs))
  | univ h _ _ =>
    rw [unfold_meaning] at q
    cases q with
    | atom _ rhs _ => exact False.elim (atom_sort rhs (eq.symm.trans h))
    | univ rhs _ _ =>
      obtain ⟨rfl,levels⟩ := univ_injective (h.symm.trans (eq.trans rhs))
      rw [levels ρ]
    | sigma _ rhs _ _ _ _ => exact False.elim (PairTerms.sum_not_sort (rhs.symm.trans (eq.symm.trans h)))
    | pi rhs _ _ _ _ => exact False.elim (no_sort_pi (h.symm.trans (eq.trans rhs)))
  | pi h _ _ _ _ dom fibers =>
    rw [unfold_meaning] at q
    cases q with
    | atom _ rhs _ => exact False.elim (atom_pi rhs (eq.symm.trans h))
    | univ rhs _ _ => exact False.elim (no_sort_pi (rhs.symm.trans (eq.symm.trans h)))
    | sigma _ rhs _ _ _ _ => exact False.elim (PairTerms.sum_not_pi (rhs.symm.trans (eq.symm.trans h)))
    | pi rhs _ domain fiber _ =>
      obtain ⟨A,B⟩ := pi_injective (h.symm.trans (eq.trans rhs))
      rw [← unfold_meaning] at domain
      obtain rfl := dom domain A
      funext f g
      apply propext
      constructor <;> intro old x y xy
      · have q := fiber x y xy
        rw [← unfold_meaning] at q
        rw [← fibers x y xy q (B.subst (one x))]
        exact old x y xy
      · have q := fiber x y xy
        rw [← unfold_meaning] at q
        rw [fibers x y xy q (B.subst (one x))]
        exact old x y xy

  | sigma _ h _ _ _ _ dom fibers =>
    rw [unfold_meaning] at q
    cases q with
    | atom _ rhs _ => exact False.elim (w.noSum (w.move rhs (eq.symm.trans h)))
    | univ rhs _ _ => exact False.elim (PairTerms.sum_not_sort (h.symm.trans (eq.trans rhs)))
    | pi rhs _ _ _ _ => exact False.elim (PairTerms.sum_not_pi (h.symm.trans (eq.trans rhs)))
    | sigma _ rhs _ domain fiber _ =>
      obtain ⟨A,B⟩ := PairTerms.sum_injective (h.symm.trans (eq.trans rhs))
      rw [← unfold_meaning] at domain
      obtain rfl := dom domain A
      funext x y
      apply propext
      constructor <;> rintro ⟨first,second⟩ <;> refine ⟨first,?_⟩
      all_goals
        have q := fiber _ _ first
        rw [← unfold_meaning] at q
        have same := fibers _ _ first q (B.subst (one _))
        first | exact same ▸ second | exact same.symm ▸ second

theorem replace_code (p : Meaning ρ n k a b r) (left : Equal a a') (right : Equal b b') :
    Meaning ρ n k a' b' r := by
  rw [unfold_meaning] at p ⊢
  cases p with
  | atom kind h j => exact .atom kind (w.move h left) (w.move j right)
  | univ h j bound => exact .univ (left.symm.trans h) (right.symm.trans j) bound
  | sigma k h j d f c => exact .sigma k (left.symm.trans h) (right.symm.trans j) d f c
  | pi h j d f c => exact .pi (left.symm.trans h) (right.symm.trans j) d f c

theorem upward (p : Meaning ρ n k a b r) (bound : n ≤ m) : Meaning ρ m k a b r := by
  rw [unfold_meaning] at p ⊢
  induction p with
  | atom kind h j => exact .atom kind h j
  | univ h j less => exact .univ h j (Nat.lt_of_lt_of_le less bound)
  | sigma k h j _ _ c ih jh => exact .sigma k h j ih jh c
  | pi h j _ _ c ih jh => exact .pi h j ih jh c

theorem atom_code (allow : w.accepts k) (left : w.atom t) (right : w.atom s) :
    Meaning ρ n k t s w.decoded := by
  rw [unfold_meaning]; exact .atom allow left right

theorem sort_code (ht : Equal t (.univ k l)) (hs : Equal s (.univ k l)) (bound : denote ρ l < n) :
    Meaning ρ n .relevant t s (Codes (Meaning ρ (denote ρ l) k)) := by
  rw [unfold_meaning]; exact .univ ht hs bound

theorem pi_code (ht : Equal t (.pi A B)) (hs : Equal s (.pi C D)) (dom : Meaning ρ n ka A C d)
    (fiber : ∀ x y, d x y → Meaning ρ n kb (plug x B) (plug y D) (c x))
    (agree : ∀ x y, d x y → c x = c y) : Meaning ρ n kb t s (Arrow d c) := by
  rw [unfold_meaning] at dom ⊢
  exact .pi ht hs dom (fun x y h => unfold_meaning ρ n ▸ fiber x y h) agree

theorem sigma_code (kind : k = sumKind ka kb) (ht : Equal t (PairTerms.sum A B)) (hs : Equal s (PairTerms.sum C D))
    (dom : Meaning ρ n ka A C d) (fiber : ∀ x y, d x y → Meaning ρ n kb (plug x B) (plug y D) (c x))
    (agree : ∀ x y, d x y → c x = c y) : Meaning ρ n k t s (PairRel d c) := by
  rw [unfold_meaning] at dom ⊢
  exact .sigma kind ht hs dom (fun x y h => unfold_meaning ρ n ▸ fiber x y h) agree

structure Laws (ρ : Nat → Nat) (n : Nat) (k : Kind) (a b : Value) (r : Rel) : Prop where
  relation : PER r
  strict : k = .strict → Irrelevant r
  reverse : Meaning ρ n k b a r
  comp : ∀ {j mid last s}, Meaning ρ n j mid last s → Equal b mid → Meaning ρ n k a last r

theorem meaning_laws (rank : Nat) :
    ∀ {k a b r}, Meaning ρ rank k a b r → Laws ρ rank k a b r := by
  induction rank using Nat.strongRecOn with
  | ind n lower =>
    intro k a b r code
    rw [unfold_meaning] at code
    induction code with
    | atom kind h j =>
      refine ⟨w.per,fun _ => w.irrelevant,atom_code kind j h,?_⟩
      intro k mid last s q e
      rw [unfold_meaning] at q
      cases q with
      | atom _ _ endCode => exact atom_code kind h endCode
      | univ start _ _ => exact False.elim (atom_sort j (e.trans start))
      | sigma _ start _ _ _ _ => exact False.elim (w.noSum (w.move j (e.trans start)))
      | pi start _ _ _ _ => exact False.elim (atom_pi j (e.trans start))
    | @univ t k l s h j bound =>
      have per : PER (Codes (Meaning ρ (denote ρ l) k)) := by
        constructor
        · rintro a b ⟨r,p⟩; exact ⟨r,(lower _ bound p).reverse⟩
        · rintro a b c ⟨r,p⟩ ⟨s,q⟩; exact ⟨r,(lower _ bound p).comp q (.beta .refl)⟩
        · rintro a b c d ⟨r,p⟩ x y; exact ⟨r,replace_code p x y⟩
      refine ⟨per,fun e => Kind.noConfusion e,sort_code j h bound,?_⟩
      intro k' mid last s' q e
      rw [unfold_meaning] at q
      cases q with
      | atom _ start _ => exact False.elim (atom_sort start (e.symm.trans j))
      | univ start endCode _ =>
        obtain ⟨rfl,levels⟩ := univ_injective (j.symm.trans (e.trans start))
        exact sort_code h (endCode.trans (.level (fun η => (levels η).symm))) bound
      | sigma _ start _ _ _ _ => exact False.elim (PairTerms.sum_not_sort (start.symm.trans (e.symm.trans j)))
      | pi start _ _ _ _ => exact False.elim (no_sort_pi (j.symm.trans (e.trans start)))
    | @pi t A B s C D ka d kb c h j _ _ coherent domain fibers =>
      have dp := domain.relation
      refine ⟨?_,?_,?_,?_⟩
      · constructor
        · intro f g rel x y xy
          have back := rel y x (dp.flip xy)
          rw [← coherent x y xy] at back
          exact (fibers x y xy).relation.flip back
        · intro f g h along next x y xy
          have second := next y y (dp.right xy)
          rw [← coherent x y xy] at second
          exact (fibers x y xy).relation.chain (along x y xy) second
        · intro f g f' g' along ef eg x y xy
          exact (fibers x y xy).relation.respects (along x y xy) (.app ef (.beta .refl)) (.app eg (.beta .refl))
      · intro isStrict f g ff gg x y xy
        have right := gg y y (dp.right xy)
        rw [← coherent x y xy] at right
        exact (fibers x y xy).strict isStrict (ff x x (dp.left xy)) right
      · apply pi_code j h domain.reverse _ coherent
        intro x y xy
        rw [coherent x y xy]
        exact (fibers y x (dp.flip xy)).reverse
      · intro k' mid last s' q e
        rw [unfold_meaning] at q
        cases q with
        | atom _ start _ => exact False.elim (atom_pi start (e.symm.trans j))
        | univ start _ _ => exact False.elim (no_sort_pi (start.symm.trans (e.symm.trans j)))
        | sigma _ start _ _ _ _ => exact False.elim (PairTerms.sum_not_pi (start.symm.trans (e.symm.trans j)))
        | pi start finish dom' fam' _ =>
          obtain ⟨eqD,eqF⟩ := pi_injective (j.symm.trans (e.trans start))
          rw [← unfold_meaning] at dom'
          obtain rfl := unique domain.reverse dom' eqD
          apply pi_code h finish (domain.comp dom' eqD) _ coherent
          intro x y xy
          have formed := fam' y y (dp.right xy)
          rw [← unfold_meaning] at formed
          exact (fibers x y xy).comp formed (eqF.subst (one y))

    | sigma kind h j _ _ coherent domain fibers =>
      have dp := domain.relation
      refine ⟨?_,?_,?_,?_⟩
      · constructor
        · rintro x y ⟨a,b⟩
          refine ⟨dp.flip a,?_⟩
          rw [← coherent _ _ a]
          exact (fibers _ _ a).relation.flip b
        · rintro x y z ⟨a,b⟩ ⟨e,f⟩
          refine ⟨dp.chain a e,?_⟩
          rw [← coherent _ _ a] at f
          exact (fibers _ _ a).relation.chain b f
        · rintro x y x' y' ⟨a,b⟩ ex ey
          have af : Equal (PairTerms.field false x) (PairTerms.field false x') := Declarative.Equal.app ex (.beta .refl (t := PairTerms.selector false))
          have bf : Equal (PairTerms.field false y) (PairTerms.field false y') := Declarative.Equal.app ey (.beta .refl (t := PairTerms.selector false))
          have self := dp.respects (dp.left a) (.beta .refl) af
          refine ⟨dp.respects a af bf,?_⟩
          rw [← coherent _ _ self]
          exact (fibers _ _ a).relation.respects b (.app ex (.beta .refl)) (.app ey (.beta .refl))
      · rintro isStrict x y ⟨a,b⟩ ⟨e,f⟩
        obtain ⟨left,right⟩ := (sumKind_strict _ _).mp (kind.symm.trans isStrict)
        have both := domain.strict left a e
        rw [← coherent _ _ both] at f
        exact ⟨both,(fibers _ _ both).strict right b f⟩
      · apply sigma_code kind j h domain.reverse _ coherent
        intro x y xy
        rw [coherent x y xy]
        exact (fibers y x (dp.flip xy)).reverse
      · intro k' mid last s' q e
        rw [unfold_meaning] at q
        cases q with
        | atom _ start _ => exact False.elim (w.noSum (w.move start (e.symm.trans j)))
        | univ start _ _ => exact False.elim (PairTerms.sum_not_sort (j.symm.trans (e.trans start)))
        | pi start _ _ _ _ => exact False.elim (PairTerms.sum_not_pi (j.symm.trans (e.trans start)))
        | sigma _ start finish dom' fam' _ =>
          obtain ⟨eqD,eqF⟩ := PairTerms.sum_injective (j.symm.trans (e.trans start))
          rw [← unfold_meaning] at dom'
          obtain rfl := unique domain.reverse dom' eqD
          apply sigma_code kind h finish (domain.comp dom' eqD) _ coherent
          intro x y xy
          have formed := fam' y y (dp.right xy)
          rw [← unfold_meaning] at formed
          exact (fibers x y xy).comp formed (eqF.subst (one y))

end

theorem empty_code (ht : Equal t EmptyCode) (hs : Equal s EmptyCode) : Meaning ρ n .strict t s Never := by
  exact atom_code (w := closedWorld) rfl ht hs

theorem empty_has_no_member (p : Meaning ρ n k EmptyCode b r) (x y : Value) : ¬ r x y := by
  have same := unique p (empty_code (ρ := ρ) (n := 0) (s := EmptyCode) (.beta .refl) (.beta .refl)) (.beta .refl)
  rw [same]; exact id

end Omega.Consistency
