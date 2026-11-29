import PhysicalScopeLookup
import RecordedScopes

namespace Omega.Strengthening.Runtime.PhysicalScopeJournal
open ScopeHistory ScopeSession

-- Appending edges leaves every existing (parent, binding) lookup at the same
-- first occurrence, even if two keys share a storage slot across generations.
private theorem keeps_entry {e : Edges} {id : Nat} (hit : snapshotEntries e key = some id) (tail : Edges) :
    snapshotEntries (e ++ tail) key = some id := by
  by_cases mem : key ∈ e
  · simpa [snapshotEntries,mem,List.idxOf_append] using hit
  · simp [snapshotEntries,mem] at hit

private def LookupLinks (before : Edges) (p : Nat) (r : Lookup) : Prop :=
  (∃ tail, r.edges = before ++ tail) ∧ ActiveEdges (snapshotEntries r.edges) p r.active

private theorem intern_entry (e : Edges) (p : Nat) (h : Key) :
    let (edges,i) := intern e p h
    (∃ tail, edges = e ++ tail) ∧ snapshotEntries edges (p,h) = some i := by
  by_cases mem : (p,h) ∈ e
  · simp [intern,snapshotEntries,mem]
  · simp [intern,snapshotEntries,mem,List.idxOf_append]

private theorem grow_links (e : Edges) (p : Nat) (xs : List Key) : LookupLinks e p (grow e p xs) := by
  induction xs generalizing e p with
  | nil => exact ⟨⟨[],by simp [grow]⟩,trivial⟩
  | cons h xs ih =>
    cases one : intern e p h with
    | mk mid i =>
      have ins := intern_entry e p h
      rw [one] at ins
      obtain ⟨⟨first,start⟩,hit⟩ := ins
      obtain ⟨⟨later,finish⟩,links⟩ := ih mid i
      refine ⟨⟨first ++ later,?_⟩,?_⟩
      · simp only [grow,one]
        rw [finish,start,List.append_assoc]
      · simp only [grow,one,ActiveEdges]
        exact ⟨finish ▸ keeps_entry hit later,links⟩

private theorem lookup_links {e : Edges} {active : List (Key × Nat)}
    (prior : ActiveEdges (snapshotEntries e) p active) (xs : List Key) : LookupLinks e p (lookup e p active xs) := by
  induction active generalizing p xs with
  | nil => exact grow_links e p xs
  | cons cell rest ih =>
    obtain ⟨k,i⟩ := cell
    cases xs with
    | nil => exact grow_links e p []
    | cons h xs =>
      by_cases same : k = h
      · subst k
        obtain ⟨⟨tail,finish⟩,links⟩ := ih prior.2 xs
        simp only [lookup,↓reduceIte,LookupLinks,ActiveEdges]
        exact ⟨⟨tail,finish⟩,finish ▸ keeps_entry prior.1 tail,links⟩
      · simpa [lookup,same] using grow_links e p (h::xs)

-- Keeping the complete continuation here checks the active binding vector
-- as well as the written edge table. A later call may reuse its common prefix.
private structure Summary (base : List Key) (s : State) (log : List Event) : Prop where
  links : ActiveEdges (snapshotEntries s.edges) 0 s.active
  continues : ∀ future, RecordedScopes.replay base [] [] (log.reverse ++ future) =
    RecordedScopes.replay base s.edges s.active future

private theorem add_call {r : Lookup} (prev : Summary base s log)
    (bound : s.bindings.take base.length = base) (same : observe base s = r) :
    Summary base {s with edges := r.edges,active := r.active} (⟨s.bindings,r.number⟩::log) := by
  subst r
  constructor
  · exact (lookup_links prev.links (s.bindings.drop base.length)).2
  · intro future
    rw [List.reverse_cons,List.append_assoc,prev.continues]
    simp [RecordedScopes.replay,observe,bound]

private theorem base_prefix (ran : Run base after (ev :: log)) : ev.bindings.take base.length = base := by
  obtain ⟨suffix,full,_⟩ := final_path ran (List.mem_cons_self ..)
  simp [full]

private theorem summary (ran : Run base s log) : Summary base s log := by
  induction ran with
  | start => exact ⟨trivial,fun _ => rfl⟩
  | driver _ _ ih => exact ⟨ih.links,ih.continues⟩
  | scopedCall prior ih => exact add_call ih (base_prefix (Run.scopedCall prior)) rfl
  | physicalCall prior receipt ih =>
    exact add_call ih (base_prefix (Run.physicalCall prior receipt)) (physical_lookup_exact receipt ih.links)

theorem active_snapshot (ran : Run base s log) : ActiveEdges (snapshotEntries s.edges) 0 s.active :=
  (summary ran).links

theorem run_replay_tail (ran : Run base s log) (future : List Event) :
    RecordedScopes.replay base [] [] (log.reverse ++ future) =
      RecordedScopes.replay base s.edges s.active future := (summary ran).continues future

theorem run_replay (ran : Run base s log) :
    RecordedScopes.replay base [] [] log.reverse = some s.edges := by
  simpa [RecordedScopes.replay] using run_replay_tail ran []

-- The edge IDs below were recorded after visiting two generations of the
-- same slot under a fixed base. Reading the newest call first would give
-- its binding the first ID and reject its actual recorded second ID.
private abbrev common : List Key := [⟨10,1⟩]
private abbrev first : Key := ⟨5,1⟩
private abbrev second : Key := ⟨5,2⟩
private abbrev newestFirst : List Event := [⟨common ++ [second],2⟩,⟨common ++ [first],1⟩]

theorem reverse_required :
    RecordedScopes.replay common [] [] newestFirst.reverse = some [(0,first),(0,second)] ∧
    RecordedScopes.replay common [] [] newestFirst = none := ⟨rfl,rfl⟩

#print axioms active_snapshot
#print axioms run_replay_tail
#print axioms run_replay
#print axioms reverse_required
end Omega.Strengthening.Runtime.PhysicalScopeJournal
