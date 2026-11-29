import GrantComparison

namespace Omega.Strengthening.GrantExample
open GlobalTerms FormationTyping
private abbrev s : Sig := fun _ => none
private abbrev Γ : Ctx 5 :=
  .ext (.ext (.ext (.ext (.ext .empty (.univ 0))
    (.pi (.var 0) (.var 1))) (.pi (.var 1) (.var 2)))
    (.pi (.pi (.var 2) (.var 3)) (.univ 0)))
    (.app (.var 0) (.var 2))
private abbrev t : Tm 5 := .var 0
private abbrev actual : Tm 5 := .app (.var 1) (.var 3)
private abbrev eta : Tm 5 := .app (.var 1) (.lam (.var 4) (.app (.var 4) (.var 0)))
private theorem selfConv (a : Tm n) : Conv s a a := ⟨_,.refl,.refl⟩
private theorem atSort {G : Ctx n} (h : Synth s G a (.univ l)) : Checks s G a (.univ l) :=
  ⟨_, h,selfConv _⟩

private theorem contextGood : GoodCtx s Γ := by
  apply GoodCtx.ext (i:=0)
  · apply GoodCtx.ext (i:=1)
    · apply GoodCtx.ext (i:=0)
      · exact .ext (.ext .empty (atSort .sort)) (atSort (.pi (i:=0) (j:=0) (.var 0) .refl (.var 1) .refl))
      · exact atSort (.pi (i:=0) (j:=0) (.var 1) .refl (.var 2) .refl)
    · exact atSort (.pi (i:=0) (j:=1) (.pi (i:=0) (j:=0) (.var 2) .refl (.var 3) .refl) .refl .sort .refl)
  · exact atSort (.app (B:=.univ 0) (.var 0) .refl (.var 2) (selfConv _))

private theorem targetFormed : Checks s Γ eta (.univ 0) := atSort
  (.app (B:=.univ 0) (.var 1) .refl (.lam (.var 4) .refl (.app (B:=.var 6) (.var 4) .refl (.var 0) (selfConv _))) (selfConv _))

private theorem readied : Nonempty (Comparison 0 0 0 s Γ t actual eta []) :=
  prepare_comparison (by intro _ _ h; contradiction) (by intro _ _ h; contradiction)
    contextGood (.var 0) targetFormed (by intro _ _ _ h; contradiction) 0


-- The context binds a type, two functions on it, a family indexed by a
-- function, and a witness belonging to the family at the first function.
private def U : Omega.Dependent.Tm n := .univ .relevant (.lit 0)
private def compiledCtx : Omega.Dependent.Ctx 5 :=
  .ext (.ext (.ext (.ext (.ext .empty U)
    (.pi (.var 0) (.var 1))) (.pi (.var 1) (.var 2)))
    (.pi (.pi (.var 2) (.var 3)) U))
    (.app (.var 0) (.var 2))
private def compiledDirect : Omega.Dependent.Tm 5 := .app (.var 1) (.var 3)
private def compiledExpanded (function : Fin 5) : Omega.Dependent.Tm 5 :=
  .app (.var 1) (.lam (.var 4) (.app (.var function.succ) (.var 0)))
private def result (a b : Omega.Dependent.Tm 5) :=
  RecursiveDecision.run 0 32 32 32 compiledCtx a b U 128


#eval show IO Unit from do
  unless result compiledDirect (compiledExpanded 3) == some (true,128) &&
      result (compiledExpanded 3) compiledDirect == some (true,128) &&
      result compiledDirect (compiledExpanded 2) == some (false,128) &&
      result (compiledExpanded 2) compiledDirect == some (false,128) do
    throw (IO.userError "Changing f to g must fail in both family comparison directions.")

private theorem runs {g₀ : Values 0} {Θ : Dependent.Ctx n} (ext : Extends .empty g₀ Γ Θ g v) :
    Certificate.checkType 0 8 8 8 Θ (lower g v actual) U 8 = some 8 ∧
    RecursiveDecision.run 0 8 8 8 Θ (lower g v actual) (lower g v eta) U 8 = some (true,8) := by
  cases ext with
  | ext e => cases e with
    | ext e => cases e with
      | ext e => cases e with
        | ext e => cases e with
          | ext e =>
            cases e
            change Certificate.checkType 0 8 8 8 compiledCtx compiledDirect U 8 = some 8 ∧
              RecursiveDecision.run 0 8 8 8 compiledCtx compiledDirect (compiledExpanded 3) U 8 = some (true,8)
            decide +kernel

private theorem verdict (p : Comparison 0 0 0 s Γ t actual eta []) :
    p.finish 8 8 8 8 8 = some 8 := by
  apply p.finish_of_runs (start := 8)
  all_goals
    obtain ⟨w,n,ctx,g,v,allowed,ext,_,_,_,_⟩ := p
    rcases w with ⟨n,wctx,values,names,form,rows,origin,retained⟩
    cases n with
    | succ j => exact False.elim (List.not_mem_nil (allowed 0))
    | zero => cases wctx; first | exact (runs ext).1 | exact (runs ext).2

theorem eta_judgment :
    ∃ p : Comparison 0 0 0 s Γ t actual eta [], p.finish 8 8 8 8 8 = some 8 ∧
      Consistency.SemanticTyping.Typed 0 p.ctx (lower p.globals p.locals t) (lower p.globals p.locals eta) := by
  obtain ⟨p⟩ := readied
  exact ⟨p,verdict p,compared_witness p (verdict p)⟩

private theorem unchanged (normal : ∀ y, ¬ Step s x y) (steps : Steps s x z) : z = x := by
  cases steps with
  | refl => rfl
  | cons step _ => exact False.elim (normal _ step)

-- Both types are already beta/delta normal. The earlier source judgment
-- can only compare them by a common reduct, which they do not have.
theorem ordinary_check_refuses_eta : ¬ Checks s Γ t eta := by
  rintro ⟨_,inferred,z,left,right⟩
  cases inferred
  have a : z = actual := unchanged (by
    intro y step
    cases step with
    | appL h => cases h
    | appR h => cases h) left
  have b : z = eta := unchanged (by
    intro y step
    cases step with
    | appL h => cases h
    | appR h =>
      cases h with
      | lamL h => cases h
      | lamR h =>
        cases h with
        | appL h => cases h
        | appR h => cases h) right
  have incompatible := (Tm.app.inj (a.symm.trans b)).2
  cases incompatible

#print axioms eta_judgment
#print axioms ordinary_check_refuses_eta
end Omega.Strengthening.GrantExample
