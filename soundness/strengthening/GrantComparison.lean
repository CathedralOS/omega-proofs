import OrdinaryWire
import SemanticCertificate

namespace Omega.Strengthening.GlobalTerms
open Omega.FormationTyping Declarative Omega.Consistency

-- The synthesized type belongs to the witness. Authorization still walks
-- the original witness and requested type, including references in each.
structure Comparison (u count level : Nat) (s : Sig) (Γ : Ctx n) (t I T : Tm n) (grants : List Nat) where
  assumptions : Telescope u (restrict s (Needed s Γ t T)) count
  size : Nat
  ctx : Dependent.Ctx size
  globals : Values size
  locals : Fin n → Dependent.Tm size
  granted : ∀ j, assumptions.name j ∈ grants
  extendsContext : Extends assumptions.ctx assumptions.values Γ ctx globals locals
  formed : Declarative.Formed u ctx
  world : Realizes u ctx (restrict s (Needed s Γ t T)) globals
  inferred : Derives u ctx (lower globals locals t) (lower globals locals I)
  target : Derives u ctx (lower globals locals T) (.univ .relevant (.lit level))

theorem prepare_comparison {Γ : Ctx n} {t I T : Tm n}
    (bounded : Bounded s count) (wf : GoodSig s) (ctx : GoodCtx s Γ)
    (inferred : Synth s Γ t I) (goal : Checks s Γ T (.univ level))
    (permit : ∀ i d, Needed s Γ t T i → s i = some d → d.body = none → i ∈ grants) (u : Nat) :
    Nonempty (Comparison u count level s Γ t I T grants) := by
  obtain ⟨w,p,Θ,g,v,allowed,ext,formed,world,locals,sorted⟩ := authorized_context bounded wf ctx goal permit u
  obtain ⟨cg,wt,_⟩ := neededRoots s Γ t T
  have inf := (synth_transport (neededClosed s Γ t T) (restrict_agrees s _) inferred cg wt).1
  exact ⟨⟨w,p,Θ,g,v,allowed,ext,formed,world,synth_derives inf g v world formed locals,sorted⟩⟩

variable {t I T : Tm n} {Γ : Ctx n}

-- A driver can supply its successful comparison directly when it has
-- already established that both operands are types in the shared universe.
theorem compared_run (p : Comparison u count level s Γ t I T grants)
    (actualSort : Derives u p.ctx (lower p.globals p.locals I) (.univ .relevant (.lit level)))
    (run : RecursiveDecision.run u steps depth limit p.ctx (lower p.globals p.locals I)
      (lower p.globals p.locals T) (.univ .relevant (.lit level)) fuel = some (true,remaining)) :
    SemanticTyping.Typed u p.ctx (lower p.globals p.locals t) (lower p.globals p.locals T) :=
  .convert (.of_ordinary p.inferred) (SemanticComparison.change_at_sort p.formed
    (.of_ordinary actualSort) (.of_ordinary p.target) run)

-- Preserve the budget returned by the shared comparator. It first checks
-- the inferred type at the requested universe and then compares both types.
def Comparison.finish (p : Comparison u count level s Γ t I T grants)
    (steps depth limit rounds fuel : Nat) : Option Nat :=
  (SemanticCertificate.compareTypes p.formed steps depth limit rounds
    (lower p.globals p.locals I) (lower p.globals p.locals T) p.target fuel).map Subtype.val

theorem Comparison.finish_of_runs (p : Comparison u count level s Γ t I T grants)
    (guard : Certificate.checkType u steps depth rounds p.ctx (lower p.globals p.locals I) (.univ .relevant (.lit level)) fuel = some start)
    (run : RecursiveDecision.run u steps depth limit p.ctx (lower p.globals p.locals I) (lower p.globals p.locals T) (.univ .relevant (.lit level)) start = some (true,left)) :
    p.finish steps depth limit rounds fuel = some left := by
  unfold Comparison.finish SemanticCertificate.compareTypes
  split
  next h => rw [guard] at h; contradiction
  next v h =>
    rw [guard] at h; cases h
    split
    next r h => rw [run] at h; cases h; rfl
    next => simp_all

theorem compared_witness (p : Comparison u count level s Γ t I T grants)
    (accepted : p.finish steps depth limit rounds fuel = some remaining) :
    SemanticTyping.Typed u p.ctx (lower p.globals p.locals t) (lower p.globals p.locals T) := by
  obtain ⟨result,_,_⟩ := Option.map_eq_some_iff.mp accepted
  exact .convert (.of_ordinary p.inferred) result.property

theorem compared_interpretation (p : Comparison u count level s Γ t I T grants)
    (accepted : p.finish steps depth limit rounds fuel = some remaining) :
    SemanticTyping.ValueEquality p.ctx (lower p.globals p.locals t) (lower p.globals p.locals t)
      (lower p.globals p.locals T) :=
  (compared_witness p accepted).interpret

-- No source check of the witness at the requested type enters this proof.
-- In a satisfying assignment, a semantic witness of a type convertible
-- to the universal type would supply an element of an empty type.
private theorem impossible_assignment (p : Comparison u count level s Γ t I T grants)
    (typed : SemanticTyping.Typed u p.ctx (lower p.globals p.locals t) (lower p.globals p.locals T))
    (target : Conv s T (.pi (.univ l) (.var 0))) :
    ∀ ρ σ τ, ¬ Envs ρ p.ctx σ τ := by
  intro ρ σ τ env
  let K := Needed s Γ t T
  have restricted := conversion_transport (K:=K) (fun _ seen _ edge => .step seen edge)
    (restrict_agrees s K) target (fun _ h => .root (by simp [roots,h])) (by simp [InSet,refs])
  have eq := lower_conv restricted p.globals p.locals p.world.unfolds
  have h := typed.interpret ρ env
  exact no_universal_value .relevant (.lit l) (h.ordinary (eq.subst σ) (eq.subst τ))

theorem compared_bottom_has_no_assignment (p : Comparison u count level s Γ t I T grants)
    (accepted : p.finish steps depth limit rounds fuel = some remaining)
    (target : Conv s T (.pi (.univ l) (.var 0))) :
    ∀ ρ σ τ, ¬ Envs ρ p.ctx σ τ :=
  impossible_assignment p (compared_witness p accepted) target

-- Recover an actual declaration from the retained telescope when the caller
-- has no local assumptions. Its original ordinal must occur in the grant list.
theorem compared_bottom_needs_grant {t I T : Tm 0}
    (p : Comparison u count level s .empty t I T grants)
    (actualSort : Derives u p.ctx (lower p.globals p.locals I) (.univ .relevant (.lit level)))
    (run : RecursiveDecision.run u steps depth limit p.ctx (lower p.globals p.locals I)
      (lower p.globals p.locals T) (.univ .relevant (.lit level)) fuel = some (true,remaining))
    (target : Conv s T (ordinaryBottom l)) :
    ∃ i d, Needed s .empty t T i ∧ s i = some d ∧ d.body = none ∧ i ∈ grants := by
  have inconsistent := impossible_assignment p (compared_run p actualSort run) target
  obtain ⟨w,p,Θ,g,v,allowed,ext,_,_,_,_⟩ := p
  cases ext
  rcases w with ⟨n,ctx,values,names,_,_,origin,_⟩
  cases n with
  | zero =>
    cases ctx
    exact False.elim (inconsistent (fun _ => 0) Fin.elim0 Fin.elim0 .empty)
  | succ n =>
    obtain ⟨_,d,row,body,_⟩ := origin 0
    classical
    by_cases used : Needed s .empty t T (names 0)
    · exact ⟨names 0,d,used,by simpa [restrict,used] using row,body,allowed 0⟩
    · simp [restrict,used] at row

open ArenaGrants StoredGraph in
theorem prepare_received_comparison {raw : Raw} {r : Reconstructed}
    (ok : authorized raw fuel grants = some (r,found)) (wf : GoodSig (signature r.graph))
    (inferred : Synth (signature r.graph) .empty r.witness I')
    (goal : Checks (signature r.graph) .empty r.expected (.univ level)) (u : Nat) :
    Nonempty (Comparison u r.graph.declarations.length level (signature r.graph)
      .empty r.witness I' r.expected grants) := by
  obtain ⟨_,done,policy⟩ := authorized_parts ok
  unfold grantsUsed at done
  obtain ⟨visited,_,equal⟩ := Option.bind_eq_some_iff.mp done
  cases equal
  apply prepare_comparison (signature_bounded _) wf .empty inferred goal _ u
  exact report_authorizes (signature_agrees r.allRows) (handles := []) .nil
    (read_exact.mp r.witnessRead) (read_exact.mp r.expectedRead) (completed_report visited.property) policy

open ArenaGrants StoredGraph OrdinaryWire in
theorem wire_checked_at_requested_type {x : Input} {r : Reconstructed} (layout : b = bytes x)
    (authorizedBytes : (scan b).bind (fun raw => authorized raw walkFuel grants) = some (r,found))
    (wf : GoodSig (signature r.graph)) (inferred : Synth (signature r.graph) .empty r.witness I')
    (goal : Checks (signature r.graph) .empty r.expected (.univ level)) (u : Nat) :
    ∃ p : Comparison u r.graph.declarations.length level (signature r.graph)
        .empty r.witness I' r.expected grants,
      ∀ steps depth limit rounds fuel remaining, p.finish steps depth limit rounds fuel = some remaining →
        SemanticTyping.Typed u p.ctx (lower p.globals p.locals r.witness) (lower p.globals p.locals r.expected) := by
  obtain ⟨p⟩ := prepare_received_comparison (authorized_from_wire layout authorizedBytes) wf inferred goal u
  exact ⟨p,fun _ _ _ _ _ _ accepted => compared_witness p accepted⟩

open ArenaGrants StoredGraph OrdinaryWire in
theorem wire_comparison_needs_grant {x : Input} {r : Reconstructed} (layout : b = bytes x)
    (authorizedBytes : (scan b).bind (fun raw => authorized raw walkFuel grants) = some (r,found))
    (p : Comparison u r.graph.declarations.length level (signature r.graph)
      .empty r.witness I' r.expected grants)
    (actualSort : Derives u p.ctx (lower p.globals p.locals I') (.univ .relevant (.lit level)))
    (run : RecursiveDecision.run u steps depth limit p.ctx (lower p.globals p.locals I')
      (lower p.globals p.locals r.expected) (.univ .relevant (.lit level)) fuel = some (true,remaining))
    (target : Conv (signature r.graph) r.expected (ordinaryBottom l)) :
    ∃ i row, x.raw.declarations[i]? = some row ∧ row.body = none ∧ i ∈ found ∧ i ∈ grants := by
  obtain ⟨decoded,done,_⟩ := authorized_parts (authorized_from_wire layout authorizedBytes)
  obtain ⟨i,d,used,hit,bodyless,granted⟩ := compared_bottom_needs_grant p actualSort run target
  obtain ⟨row,original,empty⟩ := original_opaque decoded hit bodyless
  unfold grantsUsed at done
  obtain ⟨visited,_,equal⟩ := Option.bind_eq_some_iff.mp done
  cases equal
  have roots := same_roots (Γ := .empty) (ctx := []) Paired.nil
    (read_exact.mp r.witnessRead) (read_exact.mp r.expectedRead)
  have found := (report_exact (signature_agrees r.allRows) roots (completed_report visited.property) i).mpr
    ⟨needed_seen used,d,hit,bodyless⟩
  exact ⟨i,row,original,empty,found,granted⟩

#print axioms wire_comparison_needs_grant
#print axioms wire_checked_at_requested_type
#print axioms compared_run
#print axioms compared_bottom_needs_grant
#print axioms compared_bottom_has_no_assignment
#print axioms prepare_received_comparison
#print axioms compared_witness
#print axioms compared_interpretation
end Omega.Strengthening.GlobalTerms
