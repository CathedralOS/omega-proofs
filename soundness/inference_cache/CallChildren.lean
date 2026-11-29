import CallNesting
import ReturnSequence

namespace Omega.Strengthening.Runtime.CallChildren
open Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck CallTrace CallNesting ReturnSequence

abbrev Calls := Forest Key (List Key) Key
abbrev Child := Nat × Key × Key

-- Direct children complete before their parent stores its result. A child's
-- own children belong to that child's inference, even when their keys recur.
def roots : Calls → List Child
  | .nil => []
  | .hit o k rest => (o.request.key.1,o.request.term,k) :: roots rest
  | .miss r _ rest => (r.request.key.1,r.request.term,r.child) :: roots rest

def completed : Calls → List (Entry × List Child)
  | .nil => []
  | .hit o k rest => (⟨.hit,o.bindings,o.request.key.1,o.request.term,k⟩,[]) :: completed rest
  | .miss r children rest =>
    completed children ++
      (⟨.store,r.bindings,r.request.key.1,r.request.term,r.child⟩,roots children) :: completed rest

-- Pair the heap with the independently replayed return only if both records
-- identify the same operation, binders, effective scope and two handles.
def attach : List (Entry × List Child) → List (Entry × Rows) → Option (List Row)
  | [], [] => some []
  | (e,kids)::rest, (measured,rows)::samples =>
    if e = measured then (attach rest samples).map (⟨e,rows,kids⟩ :: ·) else none
  | _, _ => none

theorem attached {calls : List (Entry × List Child)} {samples : List (Entry × Rows)}
    (ok : attach calls samples = some records) :
    records.map (fun r => (r.toEntry,r.children)) = calls ∧
    records.map (fun r => (r.toEntry,r.rows)) = samples := by
  induction calls generalizing samples records with
  | nil => cases samples <;> cases ok; exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨e,kids⟩ := c
    cases samples with
    | nil => contradiction
    | cons sample rest =>
      obtain ⟨measured,rows⟩ := sample
      simp only [attach] at ok
      split at ok
      · rename_i same
        obtain ⟨tail,done,rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨children,heaps⟩ := ih done
        simp [children,heaps,same]
      · contradiction

-- For an executed script, parsing reconstructs the full requests on the
-- stack, including the binder context saved at every miss.
theorem from_run {host : Host Key (List Key) Key}
    (ran : Execution host (.ready script ctx initial) final writes events)
    (parsed : callForest initial events = some f)
    (matched : attach (completed f) samples = some records) :
    f.events = events ∧ records.map (fun r => (r.toEntry,r.children)) = completed f ∧
    records.map (fun r => (r.toEntry,r.rows)) = samples := by
  obtain ⟨actual,found,_,same,_⟩ := from_execution ran
  have eq := Option.some.inj (parsed.symm.trans found)
  exact ⟨eq ▸ same,attached matched⟩

end Omega.Strengthening.Runtime.CallChildren
