import SessionInference

namespace Omega.Strengthening.Runtime.RecordedScopes
open ArenaGrants StoredGraph ScopeHistory CacheScope.Session
open Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck.CallTrace

-- Closed requests use scope zero directly. Open hits and misses both call the
-- interner before the table lookup, including a call under the original prefix.
def calls : List (Event Key C Key) → List ScopeSession.Event
  | [] => []
  | .hit xs q _ :: tail | .miss xs q :: tail =>
    if q.closed then calls tail else ⟨xs,q.localScope⟩ :: calls tail
  | .store _ _ :: tail => calls tail

def replay (base : List Key) (edges : Edges) (active : List (Key × Nat)) :
    List ScopeSession.Event → Option Edges
  | [] => some edges
  | x :: xs =>
    let r := ScopeSession.lookup edges 0 active (x.bindings.drop base.length)
    if x.bindings.take base.length = base ∧ r.number = x.scope then replay base r.edges r.active xs else none

theorem paths {before : Edges} (ordered : OrderedEdges before) (chain : ScopeSession.Chain before [] active)
    (done : replay base before active xs = some final) :
    (∃ tail, final = before ++ tail) ∧
    ∀ ev ∈ xs, ∃ suffix, ev.bindings = base ++ suffix ∧ path final ev.scope = some suffix := by
  induction xs generalizing before active with
  | nil => cases done; exact ⟨⟨[],by simp⟩,by simp⟩
  | cons x xs ih =>
    let r := ScopeSession.lookup before 0 active (x.bindings.drop base.length)
    by_cases kept : x.bindings.take base.length = base
    · by_cases number : r.number = x.scope
      · have rest : replay base r.edges r.active xs = some final := by
          simpa [replay,kept,← number,r] using done
        obtain ⟨ord,⟨added,more⟩,found,valid⟩ := ScopeSession.root_lookup ordered chain (x.bindings.drop base.length)
        obtain ⟨⟨tail,later⟩,restPaths⟩ := ih ord valid rest
        refine ⟨⟨added ++ tail,by simpa [more,List.append_assoc] using later⟩,?_⟩
        intro ev member
        rcases List.mem_cons.mp member with rfl | newer
        · refine ⟨ev.bindings.drop base.length,?_,?_⟩
          · exact (List.take_append_drop base.length ev.bindings).symm.trans (congrArg (fun p => p ++ ev.bindings.drop base.length) kept)
          · rw [later,← number]
            exact path_kept _ tail found
        · exact restPaths ev newer
      · have wrong : (ScopeSession.lookup before 0 active (x.bindings.drop base.length)).number ≠ x.scope := number
        simp [replay,kept,wrong] at done
    · simp [replay,kept] at done

def evidence {read : Reader} {v : View ids} {ds : List (DeclRow (Fin ids.length))}
    (live : reindex read ids = some v) (done : replay base [] [] xs = some edges) :
    RecursiveInference.ScopeEvidence v ds (registry v ds base edges) cache where
  seen := SessionInference.occurred xs
  opened := by
    intro hs ctx h i st _ bound _ seen
    obtain ⟨suffix,full,found⟩ := (paths (active:=[]) (before:=[]) (fun _ _ h => by cases h) trivial done).2 _ (of_decide_eq_true seen)
    simp [registry,found,← full,physical_bindings live hs bound]

-- Restoring a binder and then pushing a different generation must select a
-- different entry even when the physical slot and nesting depth are the same.
example :
    let a : Key := ⟨3,1⟩
    let b : Key := ⟨3,2⟩
    replay [] [] [] [⟨[a],1⟩,⟨[],0⟩,⟨[b],2⟩,⟨[a],1⟩] = some [(0,a),(0,b)] ∧
    replay [] [] [] [⟨[a],1⟩,⟨[],0⟩,⟨[b],1⟩] = none := by decide

#print axioms paths
#print axioms evidence
end Omega.Strengthening.Runtime.RecordedScopes
