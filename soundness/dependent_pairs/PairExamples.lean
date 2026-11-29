import PairDispatch

namespace Omega.DependentPairs.Examples
open Omega.Dependent Omega.Consistency Omega.FormationLevels Omega.FormationTyping Declarative

private abbrev zero := Level.lit 0
private abbrev small (k : Kind) : Term n := .univ k zero
private abbrev U : Term n := .univ .relevant (.next zero)
private abbrev oneType : Term n := .pi (small .strict) (.pi (.var 0) (.var 1))
private abbrev oneValue : Term n := .lam (small .strict) (.lam (.var 0) (.var 0))
private abbrev oneRank := Level.join (.next zero) (.join zero zero)

private theorem one_formed {Γ : Context n} : Derives 0 Γ oneType oneType (.univ .strict oneRank) :=
  .pi (.sort trivial) (.pi (.var 0) (.var 1))
private theorem one_typed {Γ : Context n} : Derives 0 Γ oneValue oneValue oneType :=
  .lam (.sort trivial) (.pi (.var 0) (.var 1)) (.lam (.var 0) (.var 1) (.var 0))

private def mixed (firstRelevant : Bool) : Term n :=
  if firstRelevant then .sigma U oneType else .sigma oneType U

private def item (firstRelevant : Bool) (k : Kind) : Term n :=
  if firstRelevant then .pair (small k) oneValue else .pair oneValue (small k)

theorem mixed_values (side : Bool) (k : Kind) : Derives 0 .empty (item side k) (item side k) (mixed side) := by
  cases side
  · exact .pair (.sigma one_formed (.sort trivial)) one_typed (.sort trivial)
  · exact .pair (.sigma (.sort trivial) one_formed) (.sort trivial) one_typed

-- Both pairs are well typed. Changing a universe-valued field changes
-- the observable kind even though the other field has a strict type.
theorem mixed_distinguishes (side : Bool) :
    ¬ Derives 0 .empty (item side .strict) (item side .relevant) (mixed side) := by
  intro eq
  let ρ : Nat → Nat := fun _ => 0
  let σ : VEnv 0 := Fin.elim0
  have env : Envs ρ Ctx.empty σ σ := .empty
  have distinct (h : At ρ (Tm.univ .relevant (.next zero)) (.univ .relevant (.next zero))
      (.univ .strict zero) (.univ .relevant zero)) : False := by
    obtain ⟨r,code⟩ := at_universe.mp h
    cases (universe_shape code).2.1
  cases side
  · have proj := (Pairs.projections (fundamental eq ρ env)).2
    simp only [item,ite_false,Bool.false_eq_true,Term.model,PairTerms.pair_sub,small,sub] at proj
    exact distinct (proj.rewrite (PairTerms.project true _ _) (PairTerms.project true _ _))
  · have proj := (Pairs.projections (fundamental eq ρ env)).1
    simp only [item,ite_true,Term.model,PairTerms.pair_sub,small,sub] at proj
    exact distinct (proj.rewrite (PairTerms.project false _ _) (PairTerms.project false _ _))

private abbrev proofs : Context 3 := .ext (.ext (.ext .empty (small .strict)) (.var 0)) (.var 1)
private abbrev bothStrict : Term 3 := .sigma (.var 2) (.var 3)
private abbrev firstProof : Term 3 := .pair (.var 1) (.var 1)
private abbrev secondProof : Term 3 := .pair (.var 0) (.var 0)

theorem strict_pairs : Derives 0 proofs firstProof secondProof bothStrict := by
  have form : Derives 0 proofs bothStrict bothStrict (.univ .strict (.join zero zero)) := .sigma (ka := .strict) (kb := .strict) (.var 2) (.var 3)
  exact .strict form (.pair form (.var 1) (.var 1)) (.pair form (.var 0) (.var 0))

-- Here the second component really depends on the first. Under z : Σ(P:Strict 0),P,
-- the inferred type of z.snd is z.fst. Both orientations of pair eta follow.
private abbrev family : Term n := .sigma (small .strict) (.var 0)
private abbrev pairCtx := Context.ext .empty (family : Term 0)
private abbrev z : Term 1 := .var 0
private abbrev expanded : Term 1 := .pair (.fst z) (.snd z)

theorem dependent_eta : Derives 0 pairCtx (.snd z) (.snd z) (.fst z) ∧
    Derives 0 pairCtx z expanded family ∧ Derives 0 pairCtx expanded z family := by
  have typed : Derives 0 pairCtx z z family := .var 0
  exact ⟨.snd typed,.pairEta typed,.symm (.pairEta typed)⟩

theorem dependent_frames : Dispatch.Trace 0 pairCtx expanded z family ∧ Dispatch.Trace 0 pairCtx z expanded family := by
  have f : Derives 0 pairCtx family family (.univ .relevant (.join (.next zero) zero)) :=
    .sigma (ka := .relevant) (kb := .strict) (.sort trivial) (.var 0)
  have base : Derives 0 pairCtx z z family := .var 0
  have a : Dispatch.Trace 0 pairCtx (.fst z) (.fst z) (small .strict) := .fst (.leaf base)
  have b : Dispatch.Trace 0 pairCtx (.snd z) (.snd z) (.fst z) := .snd (.leaf base)
  exact ⟨.pair rfl f a b,.pair rfl f a b⟩

private def level : Level → String
  | .lit i => "l " ++ toString i
  | .param i => "p " ++ toString i
  | .next l => "s " ++ level l
  | .join l r => "m " ++ level l ++ " " ++ level r

private def term : Term n → String
  | .var i => "v " ++ toString i.val
  | .univ .relevant l => "T " ++ level l
  | .univ .strict l => "S " ++ level l
  | .pi a b => "P " ++ term a ++ " " ++ term b
  | .lam a b => "L " ++ term a ++ " " ++ term b
  | .app a b => "A " ++ term a ++ " " ++ term b
  | .sigma a b => "G " ++ term a ++ " " ++ term b
  | .pair a b => "V " ++ term a ++ " " ++ term b
  | .fst p => "F " ++ term p
  | .snd p => "R " ++ term p

private def context : Context n → List String
  | .empty => []
  | .ext Γ A => context Γ ++ [term A]

private def emit (name : String) (Γ : Context n) (a b T : Term n) (equal : Bool) : IO Unit :=
  IO.println (String.intercalate "\t" [name,"0",String.intercalate "|" (context Γ),term a,term b,term T,
    if equal then "equal" else "different"])

def observations : IO Unit := do
  emit "pair-strict-components" proofs firstProof secondProof bothStrict true
  emit "pair-first-relevant" .empty (item true .strict) (item true .relevant) (mixed true) false
  emit "pair-second-relevant" .empty (item false .strict) (item false .relevant) (mixed false) false
  emit "pair-dependent-eta-left" pairCtx expanded z family true
  emit "pair-dependent-eta-right" pairCtx z expanded family true
  IO.println (String.intercalate "\t" ["dependent-second-projection","0",String.intercalate "|" (context pairCtx),
    term (.snd z),"ok " ++ term (.fst z)])

#print axioms mixed_values
#print axioms mixed_distinguishes
#print axioms strict_pairs
#print axioms dependent_eta
#print axioms dependent_frames
end Omega.DependentPairs.Examples
