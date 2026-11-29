import ParallelPreservation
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
def Codes (types : Value → Value → Rel → Prop) : Rel :=
  fun a b => ∃ r, types a b r

-- The binary type judgment records both codes' Pi shapes. Equality of
-- decoded function spaces alone need not identify their argument types.
inductive Layer (ρ : Nat → Nat) (rank : Nat) (below : (i : Nat) → i < rank → Kind → Rel) :
    Kind → Value → Value → Rel → Prop where
  | empty : Equal t EmptyCode → Equal s EmptyCode → Layer ρ rank below .strict t s Never
  | univ : Equal t (.univ k l) → Equal s (.univ k l) → (h : denote ρ l < rank) →
      Layer ρ rank below .relevant t s (below (denote ρ l) h k)
  | pi : Equal t (.pi A B) → Equal s (.pi C D) → Layer ρ rank below ka A C d →
      (∀ x y, d x y → Layer ρ rank below kb (plug x B) (plug y D) (c x)) →
      (∀ x y, d x y → c x = c y) →
      Layer ρ rank below kb t s (Arrow d c)

def Meaning (ρ : Nat → Nat) (rank : Nat) : Kind → Value → Value → Rel → Prop :=
  Nat.strongRecOn rank fun n lower => Layer ρ n (fun i h k => Codes (lower i h k))

theorem unfold_meaning (ρ : Nat → Nat) (rank : Nat) :
    Meaning ρ rank = Layer ρ rank (fun i _ k => Codes (Meaning ρ i k)) := by
  unfold Meaning Nat.strongRecOn
  rw [WellFounded.fix_eq]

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

theorem unique {ρ n k a r} {a₁} (p : Meaning ρ n k a a₁ r) {m j b b₁ s}
    (q : Meaning ρ m j b b₁ s) (eq : Equal a b) : r = s := by
  rw [unfold_meaning] at p
  induction p generalizing j b b₁ s with
  | empty h _ =>
    rw [unfold_meaning] at q
    cases q with
    | empty => rfl
    | univ rhs _ _ => exact False.elim (no_sort_empty (rhs.symm.trans (eq.symm.trans h)))
    | pi rhs _ _ _ _ => exact False.elim (no_pi_empty (rhs.symm.trans (eq.symm.trans h)))
  | univ h _ _ =>
    rw [unfold_meaning] at q
    cases q with
    | empty rhs _ => exact False.elim (no_sort_empty (h.symm.trans (eq.trans rhs)))
    | univ rhs _ _ =>
      obtain ⟨rfl,levels⟩ := univ_injective (h.symm.trans (eq.trans rhs))
      rw [levels ρ]
    | pi rhs _ _ _ _ => exact False.elim (no_sort_pi (h.symm.trans (eq.trans rhs)))
  | pi h _ _ _ _ dom fibers =>
    rw [unfold_meaning] at q
    cases q with
    | empty rhs _ => exact False.elim (no_pi_empty (h.symm.trans (eq.trans rhs)))
    | univ rhs _ _ => exact False.elim (no_sort_pi (rhs.symm.trans (eq.symm.trans h)))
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

theorem replace_code (p : Meaning ρ n k a b r) (left : Equal a a') (right : Equal b b') :
    Meaning ρ n k a' b' r := by
  rw [unfold_meaning] at p ⊢
  cases p with
  | empty h j => exact .empty (left.symm.trans h) (right.symm.trans j)
  | univ h j bound => exact .univ (left.symm.trans h) (right.symm.trans j) bound
  | pi h j d f c => exact .pi (left.symm.trans h) (right.symm.trans j) d f c

theorem upward (p : Meaning ρ n k a b r) (bound : n ≤ m) : Meaning ρ m k a b r := by
  rw [unfold_meaning] at p ⊢
  induction p with
  | empty h j => exact .empty h j
  | univ h j less => exact .univ h j (Nat.lt_of_lt_of_le less bound)
  | pi h j _ _ c ih jh => exact .pi h j ih jh c

structure PER (r : Rel) : Prop where
  flip : ∀ {x y}, r x y → r y x
  chain : ∀ {x y z}, r x y → r y z → r x z
  respects : ∀ {x y x' y'}, r x y → Equal x x' → Equal y y' → r x' y'

theorem PER.left (p : PER r) (h : r x y) : r x x := p.chain h (p.flip h)
theorem PER.right (p : PER r) (h : r x y) : r y y := p.chain (p.flip h) h

def Irrelevant (r : Rel) := ∀ {x y}, r x x → r y y → r x y

theorem empty_code (ht : Equal t EmptyCode) (hs : Equal s EmptyCode) : Meaning ρ n .strict t s Never := by
  rw [unfold_meaning]; exact .empty ht hs

theorem sort_code (ht : Equal t (.univ k l)) (hs : Equal s (.univ k l)) (bound : denote ρ l < n) :
    Meaning ρ n .relevant t s (Codes (Meaning ρ (denote ρ l) k)) := by
  rw [unfold_meaning]; exact .univ ht hs bound

theorem pi_code (ht : Equal t (.pi A B)) (hs : Equal s (.pi C D)) (dom : Meaning ρ n ka A C d)
    (fiber : ∀ x y, d x y → Meaning ρ n kb (plug x B) (plug y D) (c x))
    (agree : ∀ x y, d x y → c x = c y) : Meaning ρ n kb t s (Arrow d c) := by
  rw [unfold_meaning] at dom ⊢
  exact .pi ht hs dom (fun x y h => unfold_meaning ρ n ▸ fiber x y h) agree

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
    | empty h j =>
      refine ⟨⟨False.elim,False.elim,False.elim⟩,fun _ _ _ bad => False.elim bad,empty_code j h,?_⟩
      intro k mid last s q e
      rw [unfold_meaning] at q
      cases q with
      | empty _ endCode => exact empty_code h endCode
      | univ start _ _ => exact False.elim (no_sort_empty (start.symm.trans (e.symm.trans j)))
      | pi start _ _ _ _ => exact False.elim (no_pi_empty (start.symm.trans (e.symm.trans j)))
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
      | empty start _ => exact False.elim (no_sort_empty (j.symm.trans (e.trans start)))
      | univ start endCode _ =>
        obtain ⟨rfl,levels⟩ := univ_injective (j.symm.trans (e.trans start))
        exact sort_code h (endCode.trans (.level (fun η => (levels η).symm))) bound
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
        | empty start _ => exact False.elim (no_pi_empty (j.symm.trans (e.trans start)))
        | univ start _ _ => exact False.elim (no_sort_pi (start.symm.trans (e.symm.trans j)))
        | pi start finish dom' fam' _ =>
          obtain ⟨eqD,eqF⟩ := pi_injective (j.symm.trans (e.trans start))
          rw [← unfold_meaning] at dom'
          obtain rfl := unique domain.reverse dom' eqD
          apply pi_code h finish (domain.comp dom' eqD) _ coherent
          intro x y xy
          have formed := fam' y y (dp.right xy)
          rw [← unfold_meaning] at formed
          exact (fibers x y xy).comp formed (eqF.subst (one y))

theorem empty_has_no_member (p : Meaning ρ n k EmptyCode b r) (x y : Value) : ¬ r x y := by
  have same := unique p (empty_code (ρ := ρ) (n := 0) (s := EmptyCode) (.beta .refl) (.beta .refl)) (.beta .refl)
  rw [same]; exact id

end Omega.Consistency
