import ContextualGrants
import Consistency

namespace Omega.Consistency
open Dependent FormationLevels FormationTyping Declarative DependentRules

-- A pair from this type would have to supply a first component in Empty.
-- Its relevant fiber is well formed vacuously, even at universe rank zero.
private abbrev emptyPair := PairTerms.sum EmptyCode (wk EmptyCode)

private theorem empty_pair_code (ρ : Nat → Nat) (rank : Nat) :
    Meaning ρ rank .relevant emptyPair emptyPair (PairRel Never (fun _ => Never)) :=
  sigma_code (ka := .strict) (kb := .relevant) rfl (.beta .refl) (.beta .refl)
    (empty_code (.beta .refl) (.beta .refl))
    (fun _ _ impossible => False.elim impossible) (fun _ _ _ => rfl)

-- The retained assumptions may depend on one another. If they have a joint
-- interpretation, applying a universal inhabitant to the empty type under
-- that interpretation gives a contradiction.
theorem no_universal_under_assignment {Γ : Ctx n} (k : Kind) (l : Level)
    (witness : Tm n) (assignment : Envs ρ Γ σ τ) :
    ¬ Derivation u Γ (.typing witness (.pi (.univ k l) (.var 0))) := by
  intro checked
  have fn := fundamental checked ρ assignment
  cases k with
  | strict => exact empty_elimination (apply_at fn (empty_element ρ l))
  | relevant =>
    have arg : At ρ (.univ .relevant l) (.univ .relevant l) emptyPair emptyPair :=
      at_universe.mpr ⟨_,empty_pair_code ρ _⟩
    obtain ⟨_,_,_,code,member⟩ := apply_at fn arg
    have same := unique code (empty_pair_code ρ 0) (.beta .refl)
    rw [same] at member
    exact member.1

theorem no_universal_element (k : Kind) (l : Level) (t : Tm 0) :
    ¬ Derivation u .empty (.typing t (.pi (.univ k l) (.var 0))) :=
  no_universal_under_assignment k l t
    (Envs.empty (ρ := fun _ => 0) (σ := Fin.elim0) (τ := Fin.elim0))

#print axioms no_universal_element
end Omega.Consistency

namespace Omega.Strengthening.GlobalTerms
open ArenaGrants

def ordinaryBottom (l : Nat) : Tm 0 := .pi (.univ l) (.var 0)

private theorem bottom_formation (s : Sig) (l : Nat) :
    Checks s .empty (ordinaryBottom l) (.univ (max (l+1) l)) :=
  ⟨_,.pi .sort .refl (.var 0) .refl,_,.refl,.refl⟩

-- Unused declarations may have any well-formed type. If the witness and
-- its goal reached only definitions, strengthening would yield a closed
-- derivation in the ranked model.
theorem ordinary_bottom_needs_opaque {t : Tm 0} (bounded : Bounded s count)
    (wf : GoodSig s) (checked : Checks s .empty t (ordinaryBottom l)) :
    ∃ i d, Needed s .empty t (ordinaryBottom l) i ∧ s i = some d ∧ d.body = none := by
  apply Classical.byContradiction
  intro noneReachable
  have permit : ∀ i d, Needed s .empty t (ordinaryBottom l) i →
      s i = some d → d.body = none → i ∈ ([] : List Nat) :=
    fun i d used hit bodyless => False.elim (noneReachable ⟨i,d,used,hit,bodyless⟩)
  obtain ⟨g,derivation⟩ := no_premises
    (authorized_judgment bounded wf .empty checked (bottom_formation s l) permit 0)
  exact Consistency.no_universal_element .relevant (.lit l) (closed g t) derivation

-- Each binder names a reachable opaque declaration. Together their declared
-- types must have no satisfying assignment in the closed consistency model.
theorem bottom_grants_have_no_assignment {t : Tm 0}
    (ok : Authorized u count level s .empty t (ordinaryBottom l) grants) :
    ∃ w : Telescope u (restrict s (Needed s .empty t (ordinaryBottom l))) count,
      (∀ j, w.name j ∈ grants) ∧
      ∀ ρ σ τ, ¬ Consistency.Envs ρ w.ctx σ τ := by
  obtain ⟨w,_,_,_,_,permitted,ext,_,_,_,typed⟩ := ok
  cases ext
  refine ⟨w,permitted,?_⟩
  intro ρ σ τ assignment
  exact Consistency.no_universal_under_assignment .relevant (.lit l) _ assignment typed

#print axioms bottom_grants_have_no_assignment

-- Identify one specific ordinal in the completed walk and the caller's
-- grants. Granting an unrelated declaration cannot satisfy this conclusion.
theorem completed_bottom_needs_grant {H : Type} [DecidableEq H] {w e : H}
    {out : List (Vertex H)} {grants : List Nat} {t : Tm 0}
    {get : H → TermRow H} {rows : Nat → Option (DeclRow H)}
    (bounded : Bounded s count) (wf : GoodSig s) (checked : Checks s .empty t (ordinaryBottom l))
    (agrees : RowsAgree get rows s) (witness : Stored get w t) (expected : Stored get e (ordinaryBottom l))
    (walk : Closure.Run (next get rows) [] (heapRoots [] w e) out)
    (policy : (out.filterMap (onlyOpaque rows)).all grants.contains = true) :
    ∃ i d, Needed s .empty t (ordinaryBottom l) i ∧ s i = some d ∧ d.body = none ∧
      i ∈ out.filterMap (onlyOpaque rows) ∧ i ∈ grants := by
  obtain ⟨i,d,used,hit,bodyless⟩ := ordinary_bottom_needs_opaque bounded wf checked
  have roots := same_roots (Γ := .empty) (ctx := []) (Paired.nil) witness expected
  have found := (report_exact agrees roots (completed_report walk) i).mpr ⟨needed_seen used,d,hit,bodyless⟩
  exact ⟨i,d,used,hit,bodyless,found,List.contains_iff_mem.mp (List.all_eq_true.mp policy i found)⟩

#print axioms ordinary_bottom_needs_opaque
#print axioms completed_bottom_needs_grant
end Omega.Strengthening.GlobalTerms
