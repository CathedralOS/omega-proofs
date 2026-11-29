import RecordedScopes
import PhysicalScopeLookup

namespace Omega.Strengthening.Runtime.PhysicalScopeReadback
open ArenaGrants ScopeHistory ScopeSession
open Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck.CallTrace

structure Sample where
  subject : Key
  bindings : List Key
  result : Lookup

-- The physical table is serialized by increasing scope number. Repeated keys
-- or a parent that did not yet exist invalidate that representation.
private def linked (edges : Edges) (parent : Nat) : List (Key × Nat) → Bool
  | [] => true
  | (key,id)::rest => snapshotEntries edges (parent,key) == some id && linked edges id rest

private theorem linked_correct {parent : Nat} (ok : linked edges parent active = true) :
    ActiveEdges (snapshotEntries edges) parent active := by
  induction active generalizing parent with
  | nil => trivial
  | cons pair rest ih =>
    obtain ⟨key,id⟩ := pair
    obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨eq_of_beq row, ih tail⟩

def authentic (before : Edges) (bs : List Key) (r : Lookup) : Bool :=
  decide r.edges.Nodup &&
  (List.finRange r.edges.length).all (fun i => r.edges[i.val].1 ≤ i.val) &&
  r.edges.take before.length == before &&
  (r.edges.drop before.length).all (fun e => (activeKeys 0 r.active).contains e) &&
  linked r.edges 0 r.active && r.active.map Prod.fst == bs && activeParent 0 r.active == r.number

theorem physical {before : Edges} (ok : authentic before bs r = true) : Nonempty (PhysicalReturn before bs r) := by
  simp only [authentic,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,List.contains_iff_mem,beq_iff_eq] at ok
  exact ⟨.ofSnapshot ok.1.1.1.1.1.1 ok.1.1.1.1.1.2 ok.1.1.1.1.2 ok.1.1.1.2
    (linked_correct ok.1.1.2) ok.1.2 ok.2⟩

abbrev Request := Key × ScopeSession.Event

def requests : List (Omega.DriverFlow.RootCheck.CallTrace.Event Key C Key) → List Request
  | [] => []
  | .hit bs q _ :: tail | .miss bs q :: tail =>
    if q.closed then requests tail else (q.term,⟨bs,q.localScope⟩) :: requests tail
  | .store _ _ :: tail => requests tail

theorem requests_scopes (events : List (Omega.DriverFlow.RootCheck.CallTrace.Event Key C Key)) :
    (requests events).map Prod.snd = RecordedScopes.calls events := by
  induction events with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [requests,RecordedScopes.calls]
    all_goals first | exact ih | (split <;> simp [ih])

-- Each open lookup consumes exactly one physical snapshot. A closed key
-- takes scope zero directly and consumes no snapshot.
def verify (base : List Key) (before : Edges) : List Request → List Sample → Option Edges
  | [], [] => some before
  | (term,e)::rest, sample::later =>
    if term = sample.subject ∧ sample.bindings = e.bindings ∧ e.bindings.take base.length = base ∧
        sample.result.number = e.scope ∧ authentic before (e.bindings.drop base.length) sample.result then
      verify base sample.result.edges rest later else none
  | _, _ => none

theorem verified {before : Edges}
    (prior : ActiveEdges (snapshotEntries before) 0 active)
    (done : verify base before rs samples = some last) :
    RecordedScopes.replay base before active (rs.map Prod.snd) = some last := by
  induction rs generalizing before active samples with
  | nil =>
    cases samples with
    | nil => exact done
    | cons => contradiction
  | cons record rest ih =>
    obtain ⟨term,e⟩ := record
    cases samples with
    | nil => contradiction
    | cons sample later =>
      simp only [verify] at done
      split at done
      · rename_i ok
        obtain ⟨_,_,baseEq,idEq,checked⟩ := ok
        obtain ⟨ret⟩ := physical checked
        have next := physical_lookup_exact ret prior
        have flags := checked
        simp only [authentic,Bool.and_eq_true] at flags
        have tail := ih (linked_correct flags.1.1.2) done
        simpa only [List.map_cons,RecordedScopes.replay,next,baseEq,idEq,and_self,↓reduceIte] using tail
      · contradiction

theorem completed (done : verify base [] (requests events) samples = some last) :
    RecordedScopes.replay base [] [] (RecordedScopes.calls events) = some last := by
  rw [← requests_scopes]
  exact verified (active:=[]) trivial done

#print axioms completed
#print axioms verified
#print axioms physical
#print axioms requests_scopes
end Omega.Strengthening.Runtime.PhysicalScopeReadback
