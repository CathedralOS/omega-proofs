import Dependent

namespace Omega.IndexTyping
open Omega.Dependent

/-- A path between two types. Each beta step retains the three typing
    premises of the corresponding conversion rule. -/
inductive Cast (u : Nat) (Γ : Ctx n) : Tm n → Tm n → Prop where
  | refl : Cast u Γ A A
  | down (dom : HasType u Γ A (.univ kd i))
      (family : HasType u (.ext Γ A) B (.univ kc j)) (arg : HasType u Γ a A) :
      Cast u Γ (.app (.lam A B) a) (plug a B)
  | up (dom : HasType u Γ A (.univ kd i))
      (family : HasType u (.ext Γ A) B (.univ kc j)) (arg : HasType u Γ a A) :
      Cast u Γ (plug a B) (.app (.lam A B) a)
  | trans : Cast u Γ A B → Cast u Γ B C → Cast u Γ A C

theorem Cast.apply (path : Cast u Γ A B) (ht : HasType u Γ t A) : HasType u Γ t B := by
  induction path with
  | refl => exact ht
  | down d f a => exact .convDown d f a ht
  | up d f a => exact .convUp d f a ht
  | trans _ _ first second => exact second (first ht)

theorem Cast.symm (path : Cast u Γ A B) : Cast u Γ B A := by
  induction path with
  | refl => exact .refl
  | down d f a => exact .up d f a
  | up d f a => exact .down d f a
  | trans _ _ first second => exact second.trans first

/-- Inverting the full derivation strips only trailing type conversions.
    No typing of the function or argument is assumed. -/
private theorem inspect {t R : Tm n} (ht : HasType u Γ t R) :
    ∀ f a, t = .app f a → ∃ A B, HasType u Γ f (.pi A B) ∧
      HasType u Γ a A ∧ Cast u Γ (plug a B) R := by
  induction ht with
  | var i => intro f a eq; cases eq
  | sort scope => intro f a eq; cases eq
  | pi _ _ _ _ => intro f a eq; cases eq
  | lam _ _ _ _ _ _ => intro f a eq; cases eq
  | app fn arg _ _ =>
    intro f a eq
    cases eq
    exact ⟨_,_,fn,arg,.refl⟩
  | convDown d b arg _ _ _ _ ih =>
    intro f a eq
    obtain ⟨A,B,fn,typed,cast⟩ := ih f a eq
    exact ⟨A,B,fn,typed,cast.trans (.down d b arg)⟩
  | convUp d b arg _ _ _ _ ih =>
    intro f a eq
    obtain ⟨A,B,fn,typed,cast⟩ := ih f a eq
    exact ⟨A,B,fn,typed,cast.trans (.up d b arg)⟩

theorem invert_app (ht : HasType u Γ (.app f a) R) :
    ∃ A B, HasType u Γ f (.pi A B) ∧ HasType u Γ a A ∧ Cast u Γ (plug a B) R :=
  inspect ht f a rfl

/-- Each actual argument instantiates the codomain before the next
    function type is exposed. The terminal cast records the type originally requested. -/
inductive Steps (u : Nat) (Γ : Ctx n) : Tm n → List (Tm n) → Tm n → Prop where
  | nil : Cast u Γ T R → Steps u Γ T [] R
  | cons : Cast u Γ T (.pi A B) → HasType u Γ a A →
      Steps u Γ (plug a B) rest R → Steps u Γ T (a::rest) R

theorem Steps.precast (before : Cast u Γ A B) (s : Steps u Γ B xs C) : Steps u Γ A xs C := by
  cases s with
  | nil tail => exact .nil (before.trans tail)
  | cons toPi arg tail => exact .cons (before.trans toPi) arg tail

theorem Steps.apply (s : Steps u Γ T xs R) (head : HasType u Γ f T) :
    HasType u Γ (xs.foldl Tm.app f) R := by
  induction s generalizing f with
  | nil cast => exact cast.apply head
  | cons cast arg _ ih => exact ih (.app (cast.apply head) arg)

theorem invert_spine {xs : List (Tm n)} {f R : Tm n} (ht : HasType u Γ (xs.foldl Tm.app f) R) :
    ∃ T, HasType u Γ f T ∧ Steps u Γ T xs R := by
  induction xs generalizing f with
  | nil => exact ⟨_,ht,.nil .refl⟩
  | cons a rest ih =>
    obtain ⟨T,fn,tail⟩ := ih (f := .app f a) ht
    obtain ⟨A,B,head,typed,cast⟩ := invert_app fn
    exact ⟨_,head,.cons .refl typed (tail.precast cast)⟩

theorem Steps.split {params indices : List (Tm n)} {T R : Tm n}
    (s : Steps u Γ T (params ++ indices) R) :
    ∃ I, Steps u Γ T params I ∧ Steps u Γ I indices R := by
  induction params generalizing T with
  | nil => exact ⟨_,.nil .refl,s⟩
  | cons p ps ih =>
    cases s with
    | cons cast arg tail =>
      obtain ⟨I,pre,post⟩ := ih tail
      exact ⟨I,.cons cast arg pre,post⟩

theorem split_spine {params indices : List (Tm n)} {f R : Tm n}
    (ht : HasType u Γ ((params ++ indices).foldl Tm.app f) R) :
    ∃ T I, HasType u Γ f T ∧ Steps u Γ T params I ∧
      HasType u Γ (params.foldl Tm.app f) I ∧ Steps u Γ I indices R := by
  obtain ⟨T,head,s⟩ := invert_spine ht
  obtain ⟨I,pre,post⟩ := s.split
  exact ⟨T,I,head,pre,pre.apply head,post⟩

/-- A family index is numbered after the parameters. Its prefix contains exactly
    the preceding indices. The remaining arguments start at its instantiated codomain. -/
theorem index_argument {params indices : List (Tm n)} {f R : Tm n}
    (ht : HasType u Γ ((params ++ indices).foldl Tm.app f) R)
    (j : Nat) (valid : j < indices.length) :
    let before := (params ++ indices.take j).foldl Tm.app f
    ∃ I A B, HasType u Γ before I ∧ Cast u Γ I (.pi A B) ∧
      HasType u Γ indices[j] A ∧ HasType u Γ (.app before indices[j]) (plug indices[j] B) ∧
      Steps u Γ (plug indices[j] B) (indices.drop (j+1)) R := by
  obtain ⟨T,head,s⟩ := invert_spine ht
  have decompose : params ++ indices = (params ++ indices.take j) ++ (indices[j] :: indices.drop (j+1)) := by
    rw [List.append_assoc, List.getElem_cons_drop valid, List.take_append_drop]
  rw [decompose] at s
  obtain ⟨I,pre,tail⟩ := s.split
  cases tail with
  | cons cast arg rest =>
    have fn := pre.apply head
    exact ⟨I,_,_,fn,cast,arg,HasType.app (cast.apply fn) arg,rest⟩

namespace Example

private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev carrier : Ctx 1 := .ext .empty U
private abbrev predCtx : Ctx 2 := .ext carrier (.pi (.var 0) U)
private abbrev eltCtx : Ctx 3 := .ext predCtx (.var 1)
private abbrev proofCtx : Ctx 4 := .ext eltCtx (.app (.var 1) (.var 0))
private abbrev familyTy : Tm 4 :=
  .pi (.var 3) (.pi (.var 4) (.pi (.app (.var 4) (.var 0)) U))
private abbrev ambient := Ctx.ext proofCtx familyTy
private abbrev f : Tm 5 := .var 0
private abbrev y : Tm 5 := .var 1
private abbrev x : Tm 5 := .var 2
private abbrev pred : Tm 5 := .var 3
private abbrev X : Tm 5 := .var 4
private abbrev resultTy : Tm 5 := .app (.lam X U) x

theorem ambient_well_formed : WellFormed 0 ambient := by
  have c : WellFormed 0 carrier := .ext .empty (.sort trivial)
  have p : WellFormed 0 predCtx := .ext c (.pi (.var 0) (.sort trivial))
  have v : WellFormed 0 eltCtx := .ext p (.var 1)
  have w : WellFormed 0 proofCtx := .ext v (.app (B := U) (.var 1) (.var 0))
  exact .ext w (.pi (.var 3) (.pi (.var 4) (.pi (.app (B := U) (.var 4) (.var 0)) (.sort trivial))))

/-- The parameter and first index both have type X. Supplying x for that
    index makes the second domain P x. A final conversion changes the
    syntactic result type after all three applications. -/
theorem converted_family_application :
    HasType 0 ambient (([x] ++ [x,y]).foldl Tm.app f) resultTy := by
  have param := HasType.app (u := 0) (Γ := ambient)
    (B := .pi (.var 5) (.pi (.app (.var 5) (.var 0)) U)) (.var 0) (.var 2)
  have first := HasType.app (B := .pi (.app (.var 4) (.var 0)) U) param (.var 2)
  have second := HasType.app (B := U) first (.var 1)
  exact .convUp (.var 4) (.sort trivial) (.var 2) second

theorem second_index :
    ∃ I A B, HasType 0 ambient (.app (.app f x) x) I ∧ Cast 0 ambient I (.pi A B) ∧
      HasType 0 ambient y A ∧ HasType 0 ambient (.app (.app (.app f x) x) y) (plug y B) ∧
      Cast 0 ambient (plug y B) resultTy := by
  obtain ⟨I,A,B,fn,cast,arg,application,tail⟩ :=
    index_argument (params := [x]) (indices := [x,y]) converted_family_application 1 (by decide)
  cases tail with
  | nil finalCast => exact ⟨I,A,B,fn,cast,arg,application,finalCast⟩

theorem distinct_domains_and_result :
    HasType 0 ambient x X ∧ HasType 0 ambient y (.app pred x) ∧
    X ≠ .app pred x ∧ (U : Tm 5) ≠ resultTy := by
  refine ⟨.var 2,.var 1,?_,?_⟩ <;> intro h <;> cases h

end Example

#print axioms Cast.apply
#print axioms Cast.symm
#print axioms invert_app
#print axioms invert_spine
#print axioms split_spine
#print axioms index_argument
#print axioms Steps.split
#print axioms Example.ambient_well_formed
#print axioms Example.converted_family_application
#print axioms Example.second_index
#print axioms Example.distinct_domains_and_result
end Omega.IndexTyping
