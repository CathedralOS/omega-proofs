import Fundamental
import FunctionEtaCertificate

namespace Omega.Consistency
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative DependentRules Contextual

-- A universe cannot contain itself. Each side's universe kind and level
-- must agree, even when a proof of conversion passed through strict or eta.
theorem universe_shape (p : Meaning ρ rank h (.univ k l) (.univ j m) r) :
    h = .relevant ∧ k = j ∧ denote ρ l = denote ρ m ∧ denote ρ l < rank := by
  rw [unfold_meaning] at p
  cases p with
  | sigma _ left _ _ _ _ => exact False.elim (PairTerms.sum_not_sort left.symm)
  | atom _ left _ => exact False.elim (no_sort_empty left)
  | pi left _ _ _ _ => exact False.elim (no_sort_pi left)
  | univ left right bound =>
    obtain ⟨a,b⟩ := PiEquality.univ_injective left
    obtain ⟨c,d⟩ := PiEquality.univ_injective right
    exact ⟨rfl,a.trans c.symm,(b ρ).trans (d ρ).symm,b ρ ▸ bound⟩

theorem universe_typing (p : Derivation u Γ (.typing (.univ k l) (.univ j m))) (e : Envs ρ Γ σ τ) :
    j = .relevant ∧ denote ρ l < denote ρ m := by
  obtain ⟨_,code⟩ := at_universe.mp (fundamental p _ e)
  have h := universe_shape code
  exact ⟨h.1,h.2.2.2⟩

theorem universe_conversion (p : Derivation u Γ (.conversion (.univ k l) (.univ j m) (.univ h q)))
    (e : Envs ρ Γ σ τ) : k = j ∧ denote ρ l = denote ρ m := by
  obtain ⟨_,code⟩ := at_universe.mp (fundamental p _ e)
  have h := universe_shape code
  exact ⟨h.2.1,h.2.2.1⟩

def Bottom (l : Level) : Tm 0 := .pi (.univ .strict l) (.var 0)

theorem bottom_formed (bounded : l.Scoped u) :
    Derivation u .empty (.typing (Bottom l) (.univ .strict (.join (.next l) l))) :=
  .pi (.sort bounded) (.var 0)

private def emptyEnv : VEnv 0 := Fin.elim0

theorem empty_element (ρ : Nat → Nat) (l : Level) :
    At ρ (.univ .strict l) (.univ .strict l) EmptyCode EmptyCode :=
  at_universe.mpr ⟨_,empty_code (.beta .refl) (.beta .refl)⟩

-- A function with an empty domain needs no result for any argument.
-- This gives every relevant universe, including rank zero, a point.
theorem relevant_point (ρ : Nat → Nat) (rank : Nat) :
    ∃ A r, Meaning ρ rank .relevant A A r ∧ r EmptyCode EmptyCode := by
  let A := Tm.pi EmptyCode (wk EmptyCode)
  let c := fun _ : Value => Never
  have domain : Meaning ρ rank .strict EmptyCode EmptyCode Never := empty_code (.beta .refl) (.beta .refl)
  refine ⟨A,Arrow Never c,pi_code (.beta .refl) (.beta .refl) domain ?_ ?_,?_⟩
  · exact fun _ _ h => False.elim h
  · exact fun _ _ _ => rfl
  · exact fun _ _ h => False.elim h

theorem empty_elimination (impossible : At ρ EmptyCode T x y) : False := by
  obtain ⟨_,_,_,code,xy⟩ := impossible
  exact empty_has_no_member code _ _ xy

theorem no_closed_inhabitant (t : Tm 0) : ¬ Derivation u .empty (.typing t (Bottom l)) := by
  intro d
  let ρ := fun _ : Nat => 0
  have env : Envs ρ .empty emptyEnv emptyEnv := .empty
  have fn := fundamental d ρ env
  exact empty_elimination (apply_at fn (empty_element ρ l))

theorem receiver_refuses_bottom :
    FunctionEtaCertificate.receiveWith mode limit steps depth rounds (Bottom l) attached witness fuel = none := by
  cases accepted : FunctionEtaCertificate.receiveWith mode limit steps depth rounds (Bottom l) attached witness fuel with
  | none => rfl
  | some left =>
    have p := (FunctionEtaCertificate.exact_closed_request accepted).2.1
    exact False.elim (no_closed_inhabitant witness (of_contextual p))

-- An ordinary open binding can stand for any small strict type. Interpreting
-- that binding by Empty refutes a hypothetical derivation of an element.
theorem no_generic_element (t : Tm 1) :
    ¬ Derivation u (.ext .empty (.univ .strict l)) (.typing t (.var 0)) := by
  intro d
  let ρ := fun _ : Nat => 0
  have env : Envs ρ .empty emptyEnv emptyEnv := .empty
  have witness := fundamental d ρ (Envs.ext (A := .univ .strict l) env (empty_element ρ l))
  exact empty_elimination witness

-- The closely related positive returns an element supplied by its caller.
theorem polymorphic_identity (bounded : l.Scoped u) :
    Derivation u .empty
      (.typing (.lam (.univ .strict l) (.lam (.var 0) (.var 0)))
        (.pi (.univ .strict l) (.pi (.var 0) (.var 1)))) :=
  .lam (.sort bounded) (.pi (.var 0) (.var 1)) (.lam (.var 0) (.var 1) (.var 0))

#print axioms fundamental
#print axioms universe_shape
#print axioms universe_typing
#print axioms universe_conversion
#print axioms bottom_formed
#print axioms empty_element
#print axioms relevant_point
#print axioms empty_elimination
#print axioms no_closed_inhabitant
#print axioms receiver_refuses_bottom
#print axioms no_generic_element
#print axioms polymorphic_identity
end Omega.Consistency
