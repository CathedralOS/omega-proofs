import ParallelPreservation

namespace Omega.Consistency.PairTerms
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping Declarative PiEquality

-- A Pi in function position cannot beta-reduce. Applying it to a fixed
-- marker gives sum types their own rigid codes in the realizer syntax.
abbrev marker : Tm n := .univ .relevant (.lit 0)
def sum (A : Tm n) (B : Tm (n+1)) : Tm n := .app (.pi A B) marker
def pair (x y : Tm n) : Tm n := .lam marker (.app (.app (.var 0) (wk x)) (wk y))
def selector (second : Bool) : Tm n := .lam marker (.lam marker (.var (if second then 0 else 1)))
def field (second : Bool) (p : Tm n) : Tm n := .app p (selector second)

theorem sum_sub {s : Sub n m} (A : Tm n) (B : Tm (n+1)) :
    sub s (sum A B) = sum (sub s A) (sub (upS s) B) := rfl
theorem pair_sub {s : Sub n m} (x y : Tm n) : sub s (pair x y) = pair (sub s x) (sub s y) := by
  simp only [pair,sub,wk,sub_ren,ren_sub,marker]
  rfl
theorem field_sub {s : Sub n m} (i : Bool) (p : Tm n) : sub s (field i p) = field i (sub s p) := by
  cases i <;> rfl

theorem project (i : Bool) (x y : Tm n) : Equal (field i (pair x y)) (if i then y else x) := by
  have e : Equal (field i (pair x y)) (.app (.app (selector i) x) y) := by
    apply Equal.trans (.beta .contract)
    change Equal (.app (.app (selector i) (plug (selector i) (wk x))) (plug (selector i) (wk y))) _
    rw [plug_wk,plug_wk]
    exact .beta .refl
  apply e.trans
  apply Equal.trans (.app (.beta .contract) (.beta .refl))
  cases i
  · apply Equal.trans (.beta .contract)
    change Equal (plug y (wk x)) x
    rw [plug_wk]
    exact .beta .refl
  · exact .beta .contract

private theorem descendants {t v : Tm n} (h : Steps t v) : ∀ (A : Tm n) (B : Tm (n+1)) z,
    t = .app (.pi A B) z → ∃ C D w, v = .app (.pi C D) w ∧ Steps A C ∧ Steps B D := by
  induction h with
  | refl => exact fun A B z eq => ⟨A,B,z,eq,.refl,.refl⟩
  | cons p _ ih =>
    rintro A B z rfl
    cases p with
    | app f _ =>
      cases f with
      | pi a b =>
        obtain ⟨C,D,w,e,ac,bd⟩ := ih _ _ _ rfl
        exact ⟨C,D,w,e,.cons a ac,.cons b bd⟩

theorem sum_injective (e : Equal (sum A B) (sum C D)) : Equal A C ∧ Equal B D := by
  obtain ⟨_,p,q⟩ := equal_join e
  obtain ⟨_,_,_,rfl,ac,bd⟩ := descendants p _ _ _ rfl
  obtain ⟨_,_,_,h,cf,df⟩ := descendants q _ _ _ rfl
  cases h
  exact ⟨ac.equal.trans cf.equal.symm,bd.equal.trans df.equal.symm⟩

theorem sum_not_pi {A C : Tm n} {B D : Tm (n+1)} : ¬ Equal (sum A B) (.pi C D) := by
  intro e
  obtain ⟨_,p,q⟩ := equal_join e
  obtain ⟨_,_,_,rfl,_⟩ := descendants p _ _ _ rfl
  obtain ⟨_,_,h,_⟩ := pi_descendants q rfl
  cases h

theorem sum_not_sort {A : Tm n} {B : Tm (n+1)} : ¬ Equal (sum A B) (.univ k l) := by
  intro e
  obtain ⟨_,p,q⟩ := equal_join e
  obtain ⟨_,_,_,rfl,_⟩ := descendants p _ _ _ rfl
  obtain ⟨_,h,_⟩ := univ_descendants q rfl
  cases h

theorem sum_reduct {A : Tm n} {B : Tm (n+1)} (steps : Steps (sum A B) v) :
    ∃ C D w, v = .app (.pi C D) w := by
  obtain ⟨C,D,w,h,_⟩ := descendants steps _ _ _ rfl
  exact ⟨C,D,w,h⟩

end Omega.Consistency.PairTerms
