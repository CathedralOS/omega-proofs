import ScopeSession

namespace Omega.Strengthening.Runtime.ScopeSession
open ScopeHistory
variable {before : Edges}

-- The physical map and the ordered snapshot give the same ID for every edge.
theorem PhysicalReturn.entries_eq_snapshot (ret : PhysicalReturn before bs r) :
    ret.entries = snapshotEntries r.edges := by
  funext k
  by_cases mem : k ∈ r.edges
  · have row : r.edges[r.edges.idxOf k]? = some k := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mem),List.getElem_idxOf]
    simpa [snapshotEntries,mem] using ret.indexed row
  · simp only [snapshotEntries,mem,↓reduceIte]
    cases got : ret.entries k with
    | none => rfl
    | some id =>
      obtain ⟨_,_,row⟩ := ret.inverse got
      exact False.elim (mem (List.mem_of_getElem? row))

theorem PhysicalReturn.activeSnapshot (ret : PhysicalReturn before bs r) :
    ActiveEdges (snapshotEntries r.edges) 0 r.active :=
  ret.entries_eq_snapshot ▸ ret.links

private theorem old_number (ret : PhysicalReturn before bs r) (whole : r.edges = old ++ added)
    (mem : k ∈ old) : ret.entries k = some (old.idxOf k + 1) := by
  apply ret.indexed
  have bound := List.idxOf_lt_length_iff.mpr mem
  rw [whole,List.getElem?_append_left bound,List.getElem?_eq_getElem bound,List.getElem_idxOf]

-- Two equal keys cannot occur on opposite sides of the old snapshot boundary:
-- their two positions would force the physical map to assign two different IDs.
private theorem new_excludes_old (ret : PhysicalReturn before bs r) (whole : r.edges = old ++ added)
    (inNew : k ∈ added) (inOld : k ∈ old) : False := by
  have number := old_number ret whole inOld
  have lt := List.idxOf_lt_length_iff.mpr inOld
  obtain ⟨j,jlt,atJ⟩ := List.getElem_of_mem inNew
  have row : r.edges[old.length+j]? = some k := by
    rw [whole,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem jlt,atJ]
  have same := Option.some.inj (number.symm.trans (ret.indexed row))
  omega

private theorem parent_bound (ret : PhysicalReturn before bs r) (links : ActiveEdges ret.entries p active)
    (member : edge ∈ activeKeys p active) : p ≤ edge.1 := by
  induction active generalizing p with
  | nil => cases member
  | cons a rest ih =>
    obtain ⟨h,id⟩ := a
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_refl _
    · obtain ⟨j,rfl,row⟩ := ret.inverse links.1
      have below := ret.ordered _ _ row
      exact Nat.le_trans (by change p ≤ j+1; omega) (ih links.2 later)

-- Every appended edge occurs on the active chain. Once the chain reaches a
-- fresh ID, its descendants have larger IDs, so the earliest appended row
-- must be the current edge. This fixes the allocation order as well as the IDs.
private theorem grow_exact (ret : PhysicalReturn before bs r) (whole : r.edges = old ++ added)
    (used : ∀ edge ∈ added, edge ∈ activeKeys p active) (links : ActiveEdges ret.entries p active) :
    grow old p (active.map Prod.fst) = ⟨r.edges,active,activeParent p active⟩ := by
  induction active generalizing p old added with
  | nil =>
    cases added with
    | nil => simp [whole,grow,activeParent]
    | cons first rest => exact False.elim (by have no := used first (by simp); cases no)
  | cons a rest ih =>
    obtain ⟨h,id⟩ := a
    have cell := links.1
    by_cases existsBefore : (p,h) ∈ old
    · have number := Option.some.inj (cell.symm.trans (old_number ret whole existsBefore))
      have restUsed : ∀ e ∈ added, e ∈ activeKeys id rest := by
        intro e new
        rcases List.mem_cons.mp (used e new) with rfl | found
        · exact False.elim (new_excludes_old ret whole new existsBefore)
        · exact found
      have tail := ih whole restUsed links.2
      simp only [List.map_cons,grow,intern,existsBefore,↓reduceIte,←number,tail,activeParent]
    · obtain ⟨j,idAt,atJ⟩ := ret.inverse cell
      have above : old.length ≤ j := by
        apply Nat.le_of_not_gt
        intro small
        rw [whole,List.getElem?_append_left small] at atJ
        exact existsBefore (List.mem_of_getElem? atJ)
      cases added with
      | nil =>
        simp only [List.append_nil] at whole
        have inRange := (List.getElem?_eq_some_iff.mp atJ).1
        rw [whole] at inRange
        omega
      | cons next extra =>
        have firstRow : r.edges[old.length]? = some next := by
          simp [whole]
        have first : next = (p,h) := by
          rcases List.mem_cons.mp (used next (by simp)) with same | child
          · exact same
          · have upper := ret.ordered _ _ firstRow
            have lower := parent_bound ret links.2 child
            omega
        subst next
        have idEq := Option.some.inj (cell.symm.trans (ret.indexed firstRow))
        have newWhole : r.edges = (old ++ [(p,h)]) ++ extra := by simpa using whole
        have restUsed : ∀ e ∈ extra, e ∈ activeKeys id rest := by
          intro e new
          rcases List.mem_cons.mp (used e (List.mem_cons_of_mem _ new)) with rfl | found
          · exact False.elim (new_excludes_old ret newWhole new (by simp))
          · exact found
        have tail := ih newWhole restUsed links.2
        simp only [List.map_cons,grow,intern,existsBefore,↓reduceIte,←idEq,tail,activeParent]

-- Reusing the common part of a physically valid active vector gives exactly
-- the same edges and IDs as walking its keys again from the parent.
private theorem lookup_eq_grow (prior : ActiveEdges (snapshotEntries old) p active) (bindings : List Key) :
    lookup old p active bindings = grow old p bindings := by
  induction active generalizing p bindings with
  | nil => cases bindings <;> rfl
  | cons a rest ih =>
    obtain ⟨h,id⟩ := a
    cases bindings with
    | nil => rfl
    | cons k ks =>
      by_cases same : h = k
      · subst k
        have oldLink := prior.1
        by_cases mem : (p,h) ∈ old
        · simp only [snapshotEntries,mem,↓reduceIte,Option.some.injEq] at oldLink
          simp only [lookup,↓reduceIte,grow,intern,mem,oldLink,ih prior.2]
        · simp [snapshotEntries,mem] at oldLink
      · simp [lookup,same]

theorem physical_lookup_exact (ret : PhysicalReturn before bindings r)
    (prior : ActiveEdges (snapshotEntries before) 0 active) :
    lookup before 0 active bindings = r := by
  rw [lookup_eq_grow prior]
  have whole : r.edges = before ++ r.edges.drop before.length := by
    exact (List.take_append_drop before.length r.edges).symm.trans
      (congrArg (· ++ r.edges.drop before.length) ret.retained)
  have exactPath := grow_exact ret whole ret.appended ret.links
  rw [ret.bindingsMatch,ret.lastId] at exactPath
  exact exactPath

-- The active chain and returned ID both describe the requested binder. An
-- unrelated new edge allocated first would silently change that ID from one
-- to two. All the snapshot checks except the appended-edge requirement hold.
theorem unrelated_allocation_refused :
    let requested : Key := ⟨2,1⟩
    let unrelated : Key := ⟨3,1⟩
    let observed : Lookup := ⟨[(0,unrelated),(0,requested)],[(requested,2)],2⟩
    observed.edges.Nodup ∧ (∀ i : Fin observed.edges.length, observed.edges[i.val].1 ≤ i.val) ∧
    observed.edges.take 0 = [] ∧
    ActiveEdges (snapshotEntries observed.edges) 0 observed.active ∧
    observed.active.map Prod.fst = [requested] ∧ activeParent 0 observed.active = observed.number ∧
    (lookup [] 0 [] [requested]).number = 1 ∧ ¬ Nonempty (PhysicalReturn [] [requested] observed) := by
  intro requested unrelated observed
  refine ⟨by decide, by decide, rfl, ⟨rfl,trivial⟩, rfl, rfl, rfl, ?_⟩
  rintro ⟨bad⟩
  have used := bad.appended (0,unrelated) (by simp [observed])
  change (0,unrelated) ∈ [(0,requested)] at used
  obtain equal := List.mem_singleton.mp used
  have wrong := congrArg (fun e : Nat × Key => e.2.slot) equal
  exact (by decide : (3 : Nat) ≠ 2) wrong

#print axioms unrelated_allocation_refused

#print axioms physical_lookup_exact
#print axioms PhysicalReturn.activeSnapshot
end Omega.Strengthening.Runtime.ScopeSession
