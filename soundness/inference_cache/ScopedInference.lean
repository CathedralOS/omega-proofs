import RecursiveCacheReplay

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference Omega.DriverFlow.Handles

-- The scope log records the physical binding stack and the number returned
-- by the interner. Closed requests bypass the interner in the Rust driver.
abbrev ScopeLookup := List Key → Nat → Bool

def scopeReplay (read : Reader) (ids : List Key) (pre : List DeclarationEntry)
    (ops : Operations (σ × Table Key)) (cache : LeafCache.Primitives (Nat × σ))
    (seen : ScopeLookup) : Nat → Child ids.length (σ × Table Key)
  | 0 => fun _ _ _ => none
  | n+1 => fun hs h st => do
    let keys := hs.map (fun i => ids[i.val])
    let origin := (st.1,st.2.1)
    let r ← cachedStep read ids pre ops cache (scopeReplay read ids pre ops cache seen n) hs h st
    guard (cache.required h origin == some 0 || seen keys r.scope)
    match r.event with
    | .hit k | .stored k => return (k,r.heap.1,r.heap.2,r.table)
    | .refused _ => none

variable {read : Reader} {ids : List Key} {pre : List DeclarationEntry}
  {ops : Operations (σ × Table Key)} {cache : LeafCache.Primitives (Nat × σ)}

theorem open_scope {hs h st} (ran : cachedStep read ids pre ops cache child hs h st = some result)
    (flag : (cache.required h (st.1,st.2.1) == some 0) = false) :
    result.scope = (cache.scope (hs.map (fun i => ids[i.val])) (st.1,st.2.1)).1 := by
  let keys := hs.map (fun i => ids[i.val])
  cases returned : cache.scope keys (st.1,st.2.1) with
  | mk id heap =>
    have selected : LeafCache.selectedScope cache keys h (st.1,st.2.1) = (id,heap) := by
      cases req : cache.required h (st.1,st.2.1) with
      | none => simpa [LeafCache.selectedScope,req] using returned
      | some n => cases n with
        | zero => simp [req] at flag
        | succ _ => simpa [LeafCache.selectedScope,req] using returned
    cases (SharedCache.execution selected).mp ran <;> rfl

theorem scoped_agrees (depth : Nat) {hs h st k last}
    (done : scopeReplay read ids pre ops cache seen depth hs h st = some (k,last)) :
    memoized read ids pre ops cache depth hs h st = some (k,last) := by
  induction depth generalizing hs h st k last with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨result,ran,tail⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp tail
    refine Option.bind_eq_some_iff.mpr ⟨result,cached_extends (@ih) ran,?_⟩
    cases ev : result.event with
    | hit | stored => simpa [ev] using ret
    | refused => simp [ev] at ret

theorem scoped_all (depth : Nat) :
    scopeReplay read ids pre ops cache (fun _ _ => true) depth = memoized read ids pre ops cache depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    funext hs h st
    simp only [scopeReplay, Bool.or_true, ih, guard, ↓reduceIte, pure_bind]
    change (cachedStep read ids pre ops cache _ hs h st >>= _) = _
    conv => rhs; rw [memoized,replay]
    congr 1


#print axioms scoped_agrees
#print axioms scoped_all
end Omega.Strengthening.Runtime.RecursiveInference
