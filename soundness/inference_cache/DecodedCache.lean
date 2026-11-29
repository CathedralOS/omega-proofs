import OrdinarySynthesis
import StoredGraph

namespace Omega.Strengthening.CacheScope
open ArenaGrants StoredGraph

-- Every child row precedes its parent in a decoded graph, so the same
-- bottom-up fold used for insertion supplies a bound for every handle.
def graphBound (g : Graph) (limit : Nat) (h : Fin g.size) : Option Nat :=
  rowBound (fun i => graphBound g limit (widen h i)) limit (g.sourceRow h)
termination_by h.val
decreasing_by exact i.isLt

theorem graph_recorded (g : Graph) (limit : Nat) : Recorded (StoredGraph.get g) (graphBound g limit) limit := by
  intro h b hit
  rw [graphBound] at hit
  cases row : g.sourceRow h <;> simpa only [StoredGraph.get,row,rowBound] using hit

-- Both reads at the destination use the original handles. The source is only
-- required to supply the input and result it actually read and synthesized.
theorem decoded_cache_reuse (g : Graph) (h k : Fin g.size) (Γ : Ctx m) (Δ : Ctx n)
    (closed : graphBound g limit h = some 0)
    (input : readTerm g g.size m h = some a) (output : readTerm g g.size m k = some A)
    (typing : Synth s Γ a A) :
    ∃ t T : Tm 0, readTerm g g.size 0 h = some t ∧ readTerm g g.size 0 k = some T ∧
      Synth s .empty t T ∧ readTerm g g.size n h = some (weaken t) ∧
      readTerm g g.size n k = some (weaken T) ∧ Synth s Δ (weaken t) (weaken T) := by
  obtain ⟨t,T,it,ot,der,source,dest,typing'⟩ := reuse_closed_handles
    (graph_recorded g limit) closed (read_exact.mp input) (read_exact.mp output) typing Δ
  exact ⟨t,T,read_exact.mpr it,read_exact.mpr ot,der,read_exact.mpr source,read_exact.mpr dest,typing'⟩

-- Inference may allocate its result after the input was decoded, and a
-- different child may allocate more rows before the cache is read again.
structure Extends (before after : Graph) where
  size : before.size ≤ after.size
  rows : ∀ h : Fin before.size, after.sourceRow (h.castLE size) = before.sourceRow h

private theorem retained_bound (e : Extends g g') (limit : Nat) (h : Fin g.size) :
    graphBound g' limit (h.castLE e.size) = graphBound g limit h := by
  rw [graphBound,graphBound,e.rows]
  congr 1
  funext i
  exact retained_bound e limit (widen h i)
termination_by h.val
decreasing_by exact i.isLt

private theorem retained_read (e : Extends g g') (fuel n : Nat) (h : Fin g.size) :
    readTerm g' fuel n (h.castLE e.size) = readTerm g fuel n h := by
  induction fuel generalizing n h with
  | zero => rfl
  | succ f ih =>
    cases row : g.sourceRow h <;> simp only [readTerm,StoredGraph.get,e.rows,row] <;>
      simp only [show ∀ i, widen (h.castLE e.size) i = (widen h i).castLE e.size from fun _ => rfl, ih]

private theorem read_after (e : Extends g g') (h : Fin g.size)
    (ok : readTerm g g.size n h = some a) : readTerm g' g'.size n (h.castLE e.size) = some a :=
  read_exact.mpr (read_sound ((retained_read e g.size n h).trans ok))

theorem reuse_after_allocation (initial returned destination : Graph)
    (infer : Extends initial returned) (reuse : Extends returned destination)
    (h : Fin initial.size) (k : Fin returned.size) (Γ : Ctx m) (Δ : Ctx n)
    (closed : graphBound initial limit h = some 0)
    (input : readTerm initial initial.size m h = some a)
    (output : readTerm returned returned.size m k = some A) (typing : Synth s Γ a A) :
    ∃ t T : Tm 0, Synth s .empty t T ∧
      readTerm destination destination.size n ((h.castLE infer.size).castLE reuse.size) = some (weaken t) ∧
      readTerm destination destination.size n (k.castLE reuse.size) = some (weaken T) ∧
      Synth s Δ (weaken t) (weaken T) := by
  obtain ⟨t,T,_,_,der,ih,ik,judgment⟩ := decoded_cache_reuse returned _ k Γ Δ
    ((retained_bound infer limit h).trans closed) (read_after infer h input) output typing
  exact ⟨t,T,der,read_after reuse _ ih,read_after reuse k ik,judgment⟩

private abbrev sorts (size : Nat) : Graph where
  size := size
  sourceRow h := .sort h.val
  declarations := []

private theorem grows (h : a ≤ b) : Extends (sorts a) (sorts b) := ⟨h,fun _ => rfl⟩

-- The result row does not exist at input time. Both handles keep their
-- ordinals when a third row is inserted before the hit in another context.
example (s : Sig) (Γ : Ctx m) (Δ : Ctx n) :
    ∃ t T : Tm 0, Synth s .empty t T ∧
      readTerm (sorts 3) 3 n 0 = some (weaken t) ∧
      readTerm (sorts 3) 3 n 1 = some (weaken T) ∧ Synth s Δ (weaken t) (weaken T) := by
  apply reuse_after_allocation (sorts 1) (sorts 2) (sorts 3)
    (grows (by decide)) (grows (by decide)) 0 1 Γ Δ (limit := 4294967295)
    (a := .univ 0) (A := .univ 1)
  · rw [graphBound]; rfl
  · rfl
  · rfl
  · exact .sort

#print axioms reuse_after_allocation
#print axioms graph_recorded
#print axioms decoded_cache_reuse
end Omega.Strengthening.CacheScope
