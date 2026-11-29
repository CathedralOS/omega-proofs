import FormationInfer

namespace Omega.FormationTyping.SpineInference
open Omega.Dependent

private def sameKind : Kind → Kind → Bool
  | .relevant,.relevant | .strict,.strict => true
  | _,_ => false

private theorem kind_equal (a b : Kind) : sameKind a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameKind]

private def sameLevel : Level → Level → Bool
  | .lit a => fun | .lit b => a == b | _ => false
  | .param a => fun | .param b => a == b | _ => false
  | .next a => fun | .next b => sameLevel a b | _ => false
  | .join a c => fun | .join b d => sameLevel a b && sameLevel c d | _ => false

private theorem level_equal (a b : Level) : sameLevel a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp [sameLevel, *]

def sameTerm : Tm n → Tm n → Bool
  | .var i => fun | .var j => i == j | _ => false
  | .univ k l => fun | .univ h r => sameKind k h && sameLevel l r | _ => false
  | .pi a b => fun | .pi c d => sameTerm a c && sameTerm b d | _ => false
  | .lam a b => fun | .lam c d => sameTerm a c && sameTerm b d | _ => false
  | .app f a => fun | .app g b => sameTerm f g && sameTerm a b | _ => false

theorem term_equal (t q : Tm n) : sameTerm t q = true ↔ t = q := by
  induction t <;> cases q <;> simp [sameTerm,kind_equal,level_equal, *]

-- Both the function and argument may themselves be variable-headed spines.
-- Plugging the actual operand into the codomain determines the next domain.
def spine (Γ : Ctx n) : Tm n → Option (Tm n)
  | .var i => some (Γ.get i)
  | .app f a => do
    let .pi A B ← spine Γ f | none
    let T ← spine Γ a
    if sameTerm T A then return plug a B else none
  | .lam _ _ | .univ _ _ | .pi _ _ => none

theorem spine_sound {Γ : Ctx n} {t T : Tm n} (formed : ContextScoped u Γ)
    (ok : spine Γ t = some T) : HasType u Γ t T ∧ Scoped u t ∧ Scoped u T := by
  induction t with
  | var i =>
    cases ok
    exact ⟨.var i,trivial,formed i⟩
  | univ | pi | lam => contradiction
  | app f a hf ha =>
    cases fty : spine Γ f with
    | none => simp [spine,fty] at ok
    | some ty =>
      cases ty with
      | var | univ | lam | app => simp [spine,fty] at ok
      | pi dom body =>
        cases aty : spine Γ a with
        | none => simp [spine,fty,aty] at ok
        | some actual =>
          cases cmp : sameTerm actual dom with
          | false => simp [spine,fty,aty,cmp] at ok
          | true =>
            have eq := (term_equal actual dom).mp cmp
            subst actual
            obtain ⟨fn,fs,ft⟩ := hf formed fty
            obtain ⟨arg,ast,_⟩ := ha formed aty
            simp [spine,fty,aty,cmp] at ok
            subst T
            exact ⟨.app fn arg,⟨fs,ast⟩,scoped_sub _ _ ft.2 (Fin.cases ast (fun _ => trivial))⟩

def other : Other where
  infer := fun Γ t fuel => (spine Γ t).map (fun T => (T,fuel))

theorem other_sound : other.Sound u := by
  intro n Γ t fuel formed _ T left ok
  cases run : spine Γ t with
  | none => simp [other,run] at ok
  | some R =>
    simp [other,run] at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨typed,ts,scope⟩ := spine_sound formed.scope run
    exact ⟨Declarative.from_original typed formed.scope,ts,scope⟩

namespace Example
private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev G₁ : Ctx 1 := .ext .empty U
private abbrev G₂ : Ctx 2 := .ext G₁ (.var 0)
private abbrev G₃ : Ctx 3 := .ext G₂ (.pi (.var 1) U)
private abbrev G₄ : Ctx 4 := .ext G₃ (.pi (.var 2) (.app (.var 1) (.var 0)))
private abbrev Γ : Ctx 5 := .ext G₄ (.pi (.var 3) (.pi (.app (.var 2) (.var 0)) U))
private abbrev family (arg : Tm 5) := Tm.app (.app (.var 0) (.var 3)) arg
private abbrev dependentArg : Tm 5 := .app (.var 1) (.var 3)
private abbrev fiber := family dependentArg

-- S : Type, x : S, H : S → Type, h : (i : S) → H i,
-- F : (i : S) → H i → Type. At the second application the required
-- domain is H x, which the independent argument spine h x produces.
theorem signature_formed : WellFormed 0 Γ := by
  have g₁ : WellFormed 0 G₁ := .ext .empty (.sort trivial)
  have g₂ : WellFormed 0 G₂ := .ext g₁ (.var 0)
  have g₃ : WellFormed 0 G₃ := .ext g₂ (.pi (.var 1) (.sort trivial))
  have g₄ : WellFormed 0 G₄ :=
    .ext g₃ (.pi (.var 2) (.app (A := .var 3) (B := U) (.var 1) (.var 0)))
  exact .ext g₄ (.pi (.var 3)
    (.pi (.app (A := .var 4) (B := U) (.var 2) (.var 0)) (.sort trivial)))

private theorem scope : ContextScoped 0 Γ := scope_of_formed_context signature_formed

theorem dependent_argument :
    spine Γ fiber = some U ∧ HasType 0 Γ fiber U :=
  ⟨rfl,(spine_sound scope (t := fiber) (T := U) rfl).1⟩

theorem telescope_sort :
    asSort (infer other 0 Γ (.pi fiber (wk fiber)) 3) = some (.relevant,.lit 0,3) ∧
    Judgment 0 Γ (.pi fiber (wk fiber)) U :=
  ⟨rfl,infer_sort_correct other_sound Γ (Declarative.of_original signature_formed) (t := .pi fiber (wk fiber)) (fuel := 3) (left := 3) rfl⟩

theorem wrong_operand_refused : spine Γ (family (.var 3)) = none ∧
    infer other 0 Γ (.pi (family (.var 3)) (wk fiber)) 3 = none := ⟨rfl,rfl⟩
end Example

#print axioms term_equal
#print axioms spine_sound
#print axioms other_sound
#print axioms Example.signature_formed
#print axioms Example.dependent_argument
#print axioms Example.telescope_sort
#print axioms Example.wrong_operand_refused
end Omega.FormationTyping.SpineInference
