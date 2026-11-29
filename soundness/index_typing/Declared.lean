import Pierce
import MinorTyping

namespace Omega.IndexTyping.Declared
open Omega.Dependent
open Omega.IotaFormation.Minor (Arguments)

private theorem variable_origin (ht : HasType u Γ t T) :
    ∀ i, t = .var i → Cast u Γ (Γ.get i) T := by
  induction ht with
  | var j => intro i eq; cases eq; exact .refl
  | sort | pi | lam | app => intro _ eq; cases eq
  | convDown d b a _ _ _ _ ih =>
    intro i eq
    exact (ih i eq).trans (.down d b a)
  | convUp d b a _ _ _ _ ih =>
    intro i eq
    exact (ih i eq).trans (.up d b a)

theorem invert_variable (ht : HasType u Γ (.var i) T) : Cast u Γ (Γ.get i) T :=
  variable_origin ht i rfl

theorem variable_steps {xs : List (Tm n)} (i : Fin n) (ht : HasType u Γ (xs.foldl Tm.app (.var i)) R) :
    Steps u Γ (Γ.get i) xs R := by
  obtain ⟨T,head,steps⟩ := invert_spine ht
  exact steps.precast (invert_variable head)

-- A caller that knows the declaration can identify the exact next Pi, even
-- when exposing it takes nontrivial typed conversions. Inversion supplies
-- the operand judgment; the caller supplies only the exposed function shape.
theorem align_next (exposed : Cast u Γ T (.pi A B)) (steps : Steps u Γ T (a::rest) R) :
    HasType u Γ a A ∧ Steps u Γ (plug a B) rest R := by
  cases steps with
  | cons actual typed tail =>
    obtain ⟨eA,eB⟩ := cast_pi_injective (exposed.symm.trans actual)
    cases eA
    cases eB
    exact ⟨typed,tail⟩

-- Syntax of a telescope at its actual operands. The type of the next binder
-- is computed by plug. There are no operand-typing hypotheses in Layers.
inductive Layers : Tm n → List (Tm n) → Tm n → Prop where
  | nil : Layers T [] T
  | pi : Layers (plug a B) xs E → Layers (.pi A B) (a :: xs) E

theorem recover_prefix {xs ys : List (Tm n)} (layers : Layers T xs E)
    (steps : Steps u Γ T (xs ++ ys) R) : Arguments u Γ T xs E ∧ Steps u Γ E ys R := by
  induction layers with
  | nil => exact ⟨.nil,steps⟩
  | pi tail ih =>
    obtain ⟨arg,rest⟩ := align_next .refl steps
    obtain ⟨checked,more⟩ := ih rest
    exact ⟨.cons arg checked,more⟩

-- The declared boundary type P and the next exposed type Q may differ.
-- Each literal telescope is recovered as the existing Arguments relation.
theorem declared_split {params indices : List (Tm n)} (i : Fin n)
    (accepted : HasType u Γ ((params ++ indices).foldl Tm.app (.var i)) R)
    (parameters : Layers (Γ.get i) params P) (boundary : Cast u Γ P Q)
    (indexTelescope : Layers Q indices E) :
    Arguments u Γ (Γ.get i) params P ∧ Arguments u Γ Q indices E ∧
    HasType u Γ (params.foldl Tm.app (.var i)) Q ∧
    HasType u Γ ((params ++ indices).foldl Tm.app (.var i)) E ∧ Cast u Γ E R := by
  obtain ⟨pre,remaining⟩ := recover_prefix parameters (variable_steps i accepted)
  have post := remaining.precast boundary.symm
  obtain ⟨indicesOk,terminal⟩ := recover_prefix (ys := []) indexTelescope (by simpa using post)
  cases terminal with
  | nil finish =>
    have headOK := boundary.apply (Omega.IotaFormation.Minor.apply_typed pre (.var i))
    exact ⟨pre,indicesOk,headOK,by simpa using Omega.IotaFormation.Minor.apply_typed indicesOk headOK,finish⟩

theorem declared_index {params indices : List (Tm n)} (i : Fin n)
    (accepted : HasType u Γ ((params ++ indices).foldl Tm.app (.var i)) R)
    (j : Nat) (valid : j < indices.length)
    (earlier : Layers (Γ.get i) (params ++ indices.take j) P) (next : Cast u Γ P (.pi A B)) :
    let prior := (params ++ indices.take j).foldl Tm.app (.var i)
    Arguments u Γ (Γ.get i) (params ++ indices.take j) P ∧ HasType u Γ prior (.pi A B) ∧
      HasType u Γ indices[j] A ∧ HasType u Γ (.app prior indices[j]) (plug indices[j] B) ∧
      Steps u Γ (plug indices[j] B) (indices.drop (j+1)) R := by
  have steps := variable_steps i accepted
  have split : params ++ indices = (params ++ indices.take j) ++ indices[j] :: indices.drop (j+1) := by
    rw [List.append_assoc,List.getElem_cons_drop valid,List.take_append_drop]
  rw [split] at steps
  obtain ⟨pre,rest⟩ := recover_prefix earlier steps
  obtain ⟨arg,more⟩ := align_next next rest
  have headOK := next.apply (Omega.IotaFormation.Minor.apply_typed pre (.var i))
  exact ⟨pre,headOK,arg,.app headOK arg,more⟩

-- When any number of intermediate types require beta conversion, store each
-- particular exposure supplied by the declaration. Checked records exactly
-- the operand types at those exposures; it contains no terminal conversion.
inductive Exposures (u : Nat) (Γ : Ctx n) : Tm n → List (Tm n) → Tm n → Type where
  | nil : Exposures u Γ T [] T
  | pi (expose : Cast u Γ T (.pi A B)) (tail : Exposures u Γ (plug a B) xs E) :
      Exposures u Γ T (a::xs) E

def Exposures.Checked : Exposures u Γ T xs E → Prop
  | .nil => True
  | .pi (A := A) (a := a) _ tail => HasType u Γ a A ∧ tail.Checked

theorem recover_exposures {xs ys : List (Tm n)} (decl : Exposures u Γ T xs E)
    (steps : Steps u Γ T (xs ++ ys) R) : decl.Checked ∧ Steps u Γ E ys R := by
  induction decl with
  | nil => exact ⟨trivial,steps⟩
  | pi expose _ ih =>
    obtain ⟨typed,remaining⟩ := align_next expose steps
    obtain ⟨checked,more⟩ := ih remaining
    exact ⟨⟨typed,checked⟩,more⟩

open Omega.IotaFormation.Minor (Raw Globals decode spine decode_spine)

theorem decoded_variable_steps (g : Globals n) (i : Fin n) (h : Raw) (xs : List Raw)
    (headRead : decode g h = some (.var i)) (argsRead : xs.mapM (decode g) = some args)
    (wholeRead : decode g (spine h xs) = some t) (accepted : HasType u Γ t R) :
    Steps u Γ (Γ.get i) args R := by
  have eq := Option.some.inj ((decode_spine g h xs headRead argsRead).symm.trans wholeRead)
  cases eq
  exact variable_steps i accepted

-- X : Type, a : X, F : (fun Y : Type => Y → Y) X. The third declaration
-- exposes its function type only after one checked beta conversion.
private abbrev universeZero : Tm n := .univ .relevant (.lit 0)
private def typeRedex (X : Tm n) : Tm n :=
  .app (.lam universeZero (.pi (.var 0) (.var 1))) X
private def exampleCtx : Ctx 3 := .ext (.ext (.ext .empty universeZero) (.var 0)) (typeRedex (.var 1))

theorem converted_boundary_example :
    Arguments 0 exampleCtx (.pi (.var 2) (.var 3)) [.var 1] (.var 2) := by
  have boundary : Cast 0 exampleCtx (exampleCtx.get 0) (.pi (.var 2) (.var 3)) :=
    Cast.down (A := universeZero) (B := .pi (.var 0) (.var 1)) (a := .var 2)
      (.sort trivial) (.pi (.var 0) (.var 1)) (.var 2)
  have applied : HasType 0 exampleCtx (.app (.var 0) (.var 1)) (.var 2) :=
    HasType.app (A := .var 2) (B := .var 3) (boundary.apply (.var 0)) (.var 1)
  exact (declared_split (params := []) (indices := [.var 1]) 0 applied .nil boundary (.pi .nil)).2.1

theorem converted_boundary_wrong_domain :
    ¬ Cast 0 exampleCtx (Tm.pi (.var 2) (.var 3)) (.pi universeZero (.var 3)) := by
  intro wrong
  cases (cast_pi_injective wrong).1

#print axioms decoded_variable_steps
#print axioms converted_boundary_example
#print axioms converted_boundary_wrong_domain
#print axioms invert_variable
#print axioms variable_steps
#print axioms align_next
#print axioms recover_prefix
#print axioms declared_split
#print axioms declared_index
#print axioms recover_exposures
end Omega.IndexTyping.Declared
