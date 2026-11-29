import RecursiveRefinement

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference Omega.DriverFlow.Handles

variable {read : Reader} {ids : List Key} {pre : List DeclarationEntry}
  {v : View ids} {ds : List (DeclRow (Fin ids.length))}
  {small big : Child ids.length (σ × Table Key)} {ops : Operations (σ × Table Key)} {cache : LeafCache.Primitives (Nat × σ)}

private theorem fresh_extends
    (extendsChild : ∀ {xs h st k next}, small xs h st = some (k,next) → big xs h st = some (k,next))
    (done : freshBody read ids pre ops small hs keys h row table st = some result) :
    freshBody read ids pre ops big hs keys h row table st = some result := by
  obtain ⟨u,allowed,tail⟩ := Option.bind_eq_some_iff.mp done
  refine Option.bind_eq_some_iff.mpr ⟨u,allowed,?_⟩
  obtain ⟨⟨k,last⟩,computed,ret⟩ := Option.bind_eq_some_iff.mp tail
  exact Option.bind_eq_some_iff.mpr ⟨(k,last),dispatch_extends extendsChild computed,ret⟩

private theorem cached_extends
    (extendsChild : ∀ {xs h st k next}, small xs h st = some (k,next) → big xs h st = some (k,next))
    (done : cachedStep read ids pre ops cache small hs h st = some result) :
    cachedStep read ids pre ops cache big hs h st = some result := by
  cases sel : LeafCache.selectedScope cache (hs.map (fun i => ids[i.val])) h (st.1,st.2.1) with
  | mk scope start =>
    apply (SharedCache.execution sel).mpr
    cases (SharedCache.execution sel).mp done with
    | hit found => exact .hit found
    | stored miss row body => exact .stored miss row (fresh_extends extendsChild body)
    | refused miss row body => exact .refused miss row (fresh_extends extendsChild body)

-- If a replay accepts every hit it encounters, removing the permit check
-- preserves the result, remaining budget, heap and complete cache table.
theorem replay_agrees (depth : Nat)
    {hs h st k last} (done : replay read ids pre ops cache permit depth hs h st = some (k,last)) :
    memoized read ids pre ops cache depth hs h st = some (k,last) := by
  induction depth generalizing hs h st k last with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨result,ran,ret⟩ := Option.bind_eq_some_iff.mp done
    refine Option.bind_eq_some_iff.mpr ⟨result,cached_extends (@ih) ran,?_⟩
    cases ev : result.event with
    | hit out =>
      by_cases yes : permit hs result.scope h out = true
      · simpa [ev,yes] using ret
      · simp [ev,yes] at ret
    | stored out => simpa [ev] using ret
    | refused out => simp [ev] at ret

theorem checked
    (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (e : Effects read v pre ds ops)
    (tickets : ∀ {xs scope h k}, permit xs scope h k = true → Hit read v ds xs scope h k)
    (readRow : ∀ {h s r}, cache.read h s = some r → read h = some r)
    (context : readBindings (v.graph ds) hs = some ctx)
    (done : replay read ids pre ops cache permit depth hs h st = some (k,last)) :
    memoized read ids pre ops cache depth hs h st = some (k,last) ∧
    PhysicalTyping read (signature (v.graph ds)) ctx h k :=
  ⟨replay_agrees depth done, OrdinaryInference.typed live packed (replay_observed packed e tickets depth readRow done) context⟩

#print axioms replay_agrees
#print axioms checked
end Omega.Strengthening.Runtime.RecursiveInference
