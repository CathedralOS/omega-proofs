import Methods

namespace Omega.IotaFormation.Example
open Omega.Dependent
open Omega.IotaFormation.Minor

private abbrev U : Tm n := .univ .relevant (.lit 0)

-- The ambient variables are X, z : X, S : X → X and a step polymorphic in
-- the motive. The recursor adds P : X → Type and its prior method zCase : P z.
private def sigType : Ctx 1 := .ext .empty U
private def sigZero : Ctx 2 := .ext sigType (.var 0)
private def sigSucc : Ctx 3 := .ext sigZero (.pi (.var 1) (.var 2))
private def stepType : Tm 3 :=
  .pi (.pi (.var 2) U) (.pi (.var 3)
    (.pi (.app (.var 1) (.var 0)) (.app (.var 2) (.app (.var 3) (.var 1)))))
private def sigStep : Ctx 4 := .ext sigSucc stepType
private def withMotive : Ctx 5 := .ext sigStep (.pi (.var 3) U)
def branchContext : Ctx 6 := .ext withMotive (.app (.var 0) (.var 3))

private theorem universe_typed (Γ : Ctx n) :
    HasType 0 Γ (.univ .relevant (.lit 0)) (.univ .relevant (.next (.lit 0))) := .sort trivial

private theorem carrier_context : WellFormed 0 sigSucc :=
  .ext (.ext (.ext .empty (universe_typed _)) (.var 0)) (.pi (.var 1) (.var 2))

theorem context_formed : WellFormed 0 branchContext := by
  have hStep : WellFormed 0 sigStep := by
    refine .ext carrier_context (.pi (.pi (.var 2) (universe_typed _)) (.pi (.var 3)
      (HasType.pi (kd := .relevant) (kc := .relevant) (i := .lit 0) (j := .lit 0) ?_ ?_)))
    · exact HasType.app (B := .univ .relevant (.lit 0)) (.var 1) (.var 0)
    · exact HasType.app (B := .univ .relevant (.lit 0)) (.var 2)
        (HasType.app (B := .var 6) (.var 3) (.var 1))
  have hP : WellFormed 0 withMotive := .ext hStep (.pi (.var 3) (universe_typed _))
  exact .ext hP (HasType.app (B := .univ .relevant (.lit 0)) (.var 0) (.var 3))

-- The family declaration (0) and successor declaration (2) are interpreted
-- by distinct variables in the ambient signature, both at empty universes.
def globals : Globals 6
  | 0, [] => some (.var 5)
  | 2, [] => some (.var 3)
  | _, _ => none

def successor : Ctor := ⟨0, [.global 0 []], [⟨0,0,[],[]⟩], []⟩

def methodType : Tm 6 :=
  .pi (.var 5) (.pi (.app (.var 2) (.var 0))
    (.app (.var 3) (.app (.var 5) (.var 1))))

-- First the field has type X. The recursive proof domain is P x; the
-- conclusion after both binders is P (S x). The motive and constructor
-- spine are checked separately at their own binder depths.
theorem successor_requires :
    (methodDesc 0 1 0 1 [] successor).Requires 0 globals branchContext := by
  constructor
  · exact ⟨.var 5, .relevant, .lit 0, rfl, .var 5⟩
  · intro X hX
    have eqX : some (.var 5 : Tm 6) = some X := hX
    cases Option.some.inj eqX
    constructor
    · refine ⟨.var 2, .pi (.var 6) U, [], .var 0, .var 6, [], .var 6, U,
        .relevant, .lit 0, rfl, rfl, rfl, rfl, .var 2, .nil, .var 0, .nil, rfl⟩
    · intro PX hPX
      have eqPX : some (.app (.var 2) (.var 0) : Tm 7) = some PX := hPX
      cases Option.some.inj eqPX
      exact ⟨.var 3, .pi (.var 7) U, [], .var 5, .pi (.var 7) (.var 8), [.var 1], .var 7, U,
        .relevant, .lit 0, rfl, rfl, rfl, rfl, .var 3, .nil, .var 5,
        .cons (.var 1) .nil, rfl⟩

theorem successor_formed : Sorted 0 globals branchContext (generated 0 1 0 1 [] successor) :=
  generated_formed _ _ _ _ _ _ successor_requires

theorem successor_decodes : decode globals (generated 0 1 0 1 [] successor) = some methodType := rfl

theorem successor_applied :
    HasType 0 branchContext (.app (.app (.app (.var 2) (.var 1)) (.var 4)) (.var 0))
      (.app (.var 1) (.app (.var 3) (.var 4))) := by
  let body : Tm 7 := .pi (.var 6) (.pi (.app (.var 1) (.var 0))
    (.app (.var 2) (.app (.var 6) (.var 1))))
  have generic : HasType 0 branchContext (.var 2) (.pi (.pi (.var 5) U) body) := .var 2
  have step : HasType 0 branchContext (.app (.var 2) (.var 1)) methodType :=
    HasType.app (B := body) generic (.var 1)
  have supplies : Supplies 0 branchContext globals Tm.var
      (fieldDomains 1 1 successor ++ (hypotheses 1 1 successor).map Description.code)
      (finalGoal 0 1 0 1 [] successor).code [.var 4, .var 0]
      (.app (.var 1) (.app (.var 3) (.var 4))) := by
    apply Supplies.next (A := .var 5) rfl (HasType.var 4)
    apply Supplies.next (A := .app (.var 2) (.var 0)) rfl (HasType.var 0)
    exact Supplies.done (g := weaken (weaken globals))
      (b := (finalGoal 0 1 0 1 [] successor).code)
      (s := Fin.cases (.var 0 : Tm 6) (Fin.cases (.var 4) Tm.var))
      (B := .app (.var 3) (.app (.var 5) (.var 1))) rfl
  exact checked_method_application 0 1 0 1 [] successor successor_decodes step supplies

theorem successor_result_distinguishes_major :
    (.app (.var 1) (.app (.var 3) (.var 4)) : Tm 6) ≠ .app (.var 1) (.var 4) := by
  intro eq
  cases eq

theorem wrong_constructor_universe :
    decode globals (.global 2 [.lit 0]) = none := rfl

#print axioms successor_requires
#print axioms context_formed
#print axioms successor_formed
#print axioms successor_decodes
#print axioms successor_applied
#print axioms successor_result_distinguishes_major
#print axioms wrong_constructor_universe
end Omega.IotaFormation.Example
