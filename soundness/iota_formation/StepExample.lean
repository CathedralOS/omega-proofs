import TypedStep
import Example

namespace Omega.IotaFormation.StepExample
open Omega.Dependent Omega.Iota.Assembly
open Omega.IotaFormation.Minor Omega.IotaFormation.ChildTyping Omega.IotaFormation.TypedStep

private abbrev U : Tm n := .univ .relevant (.lit 0)
-- Add a recursor variable to the already formed context X, z, S, step, P, zCase.
-- Its method takes a recursive value at x and must return one at S x.
private def recType : Tm 6 :=
  .pi (.pi (.var 5) U)
    (.pi (.app (.var 0) (.var 5))
      (.pi (.pi (.var 7) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.var 7) (.var 1)))))
        (.pi (.var 8) (.app (.var 3) (.var 0)))))

def Γ := Ctx.ext Example.branchContext recType

private def sorted (Δ : Ctx n) (A : Tm n) := ∃ k l, HasType 0 Δ A (.univ k l)
private theorem pi_sorted (a : sorted Δ A) (b : sorted (.ext Δ A) B) : sorted Δ (.pi A B) := by
  obtain ⟨_,_,ha⟩ := a
  obtain ⟨_,_,hb⟩ := b
  exact ⟨_,_, .pi ha hb⟩

theorem context_formed : WellFormed 0 Γ := by
  have h : sorted Example.branchContext recType := by
    unfold recType
    apply pi_sorted
    · apply pi_sorted
      · exact ⟨_,_, .var 5⟩
      · exact ⟨_,_, HasType.sort (l := .lit 0) trivial⟩
    apply pi_sorted
    · exact ⟨_,_, HasType.app (B := U) (.var 0) (.var 5)⟩
    apply pi_sorted
    · apply pi_sorted
      · exact ⟨_,_, .var 7⟩
      apply pi_sorted
      · exact ⟨_,_, HasType.app (B := U) (.var 2) (.var 0)⟩
      · exact ⟨_,_, HasType.app (B := U) (.var 3) (HasType.app (B := .var 10) (.var 7) (.var 1))⟩
    apply pi_sorted
    · exact ⟨_,_, .var 8⟩
    · exact ⟨_,_, HasType.app (B := U) (.var 3) (.var 0)⟩
  obtain ⟨_,_,h⟩ := h
  exact .ext Example.context_formed h

private def field : RecField := ⟨0,0,[],[]⟩
private def method : Raw := .app (.var 3) (.var 2)
private def ls : List Level := [.lit 0]
private def live : Globals 7
  | 0, [] => some (.var 6)
  | 2, [] => some (.var 4)
  | 3, [.lit 0] => some (.var 0)
  | _, _ => none
-- This child is direct and unindexed. Its binder and index lists are empty, so the
-- result holds for every implementation of the two template-instantiation operations.
private def callWith (levels : Raw → List Level → Except Nat Raw)
    (under : Raw → Nat → List Raw → Raw) : Call :=
  ⟨levels, under, ⟨0,0,1,2,0⟩,
   [.var 2, .var 1, method, .app (.global 2 []) (.var 5)], [.var 5], ls⟩
private def σ : Sub 6 7 := fun i => .var i.succ

private abbrev sm : Tm 7 := .app (.var 3) (.var 2)
private abbrev pre : Tm 7 := .app (.app (.app (.var 0) (.var 2)) (.var 1)) sm
private abbrev recResult : Tm 7 := .pi (.var 6) (.app (.var 3) (.var 0))
private abbrev methodTy : Tm 7 := .pi (.var 6) (.pi (.app (.var 3) (.var 0))
    (.app (.var 4) (.app (.var 6) (.var 1))))

private theorem method_typed : HasType 0 Γ sm methodTy := by
  let B : Tm 8 := .pi (.var 7) (.pi (.app (.var 1) (.var 0)) (.app (.var 2) (.app (.var 7) (.var 1))))
  exact HasType.app (B := B) (.var 3) (.var 2)

private theorem prefix_typed : HasType 0 Γ pre recResult := by
  let rest : Tm 8 :=
    .pi (.app (.var 0) (.var 6))
      (.pi (.pi (.var 8) (.pi (.app (.var 2) (.var 0)) (.app (.var 3) (.app (.var 8) (.var 1)))))
        (.pi (.var 9) (.app (.var 3) (.var 0))))
  have first := HasType.app (u:=0) (Γ:=Γ) (B:=rest) (HasType.var 0) (HasType.var 2)
  let tail : Tm 8 := .pi (.pi (.var 7) (.pi (.app (.var 4) (.var 0)) (.app (.var 5) (.app (.var 7) (.var 1)))))
    (.pi (.var 8) (.app (.var 5) (.var 0)))
  have second := HasType.app (B:=tail) first (HasType.var 1)
  exact HasType.app (B:=wk recResult) second method_typed

private abbrev hypothesisTy : Tm 7 := .app (.var 2) (.var 5)
private abbrev ihTerm : Tm 7 := .app pre (.var 5)
private def rawPrefix : Raw := .app (.app (.app (.global 3 ls) (.var 2)) (.var 1)) method
private def rawIH : Raw := .app rawPrefix (.var 5)
private def rawOut : Raw := .app (.app method (.var 5)) rawIH

section
variable (levels : Raw → List Level → Except Nat Raw) (under : Raw → Nat → List Raw → Raw)
local notation "call" => (callWith levels under)

private theorem child_typed :
    ForChild (call).instantiateLevels (call).instantiateUnder (call).layout (call).args (call).fields
      (call).universes field (.var 2) 0 live Γ hypothesisTy := by
  intro h leveled agree
  constructor
  · exact ⟨pre,recResult,.var 2,.pi (.var 6) U,.var 5,.var 6,[],[],.var 6,
      .app (.var 3) (.var 0),U,.relevant,.lit 0,rfl,rfl,rfl,rfl,rfl,
      prefix_typed,.nil,.var 2,.nil,.var 5,.nil,rfl,rfl⟩
  · rfl

private theorem checked_operands : Operands call 1 1 0 live Γ
    Example.successor.recs.zipIdx Example.globals σ (fieldDomains 1 1 Example.successor) (call).fields := by
  refine ⟨.var 5, .var 5, rfl, rfl, HasType.var 5, ?_⟩
  refine ⟨.app (.var 2) (.var 0), .var 2, rfl, child_typed levels under, ?_⟩
  intro t ht
  trivial

private def rules : List (List (Record Raw)) := [[],[record field]]
private abbrev result : Tm 7 := .app (.app sm (.var 5)) ihTerm
private abbrev motiveAtSucc : Tm 7 := .app (.var 2) (.app (.var 4) (.var 5))

-- The result is the declared motive applied to S z, after supplying both
-- z as the ordinary field and R P zCase (step P) z as its recursive hypothesis.
theorem successor_step : reduce (call).operations Raw.global (call).layout (call).args (call).fields (call).universes rules 1 =
    some rawOut ∧ HasType 0 Γ result motiveAtSucc := by
  have ran : reduce (call).operations Raw.global (call).layout (call).args (call).fields (call).universes rules 1 = some rawOut := rfl
  refine ⟨ran, ?_⟩
  obtain ⟨hs,xs,C,t,ihs,decoded,out,supplied,typed⟩ :=
    typed_step (g:=Example.globals) (s:=σ) (live:=live) (Δ:=Γ) (u:=0)
      (method:=method) (fn:=sm) (T:=Example.methodType)
      call Example.successor 1 (by change 1 < 2; decide) [] rules rfl
      (by
        intro f hf
        have h : f = field := by simpa [Example.successor, field] using hf
        subst f
        decide)
      rfl Example.successor_decodes rfl method_typed (checked_operands levels under) ran
  have hsEq : some [rawIH] = some hs := ihs
  cases Option.some.inj hsEq
  have xsEq : some [.var 5,ihTerm] = some xs := decoded
  cases Option.some.inj xsEq
  have tEq : some result = some t := out
  cases Option.some.inj tEq
  cases supplied with
  | next d₁ h₁ tail =>
    cases tail with
    | next d₂ h₂ final =>
      cases final with
      | done goal =>
        have eq : some (.app (.var 3) (.app (.var 5) (.var 1)) : Tm 8) = _ := goal
        cases Option.some.inj eq
        exact typed

end

#print axioms context_formed
#print axioms successor_step

end Omega.IotaFormation.StepExample
