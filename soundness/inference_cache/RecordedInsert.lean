import AllocationExecution

namespace Omega.Strengthening.Runtime.RecursiveInference.RecordedInsert
open ArenaGrants ArenaSummary ArenaAllocationLog

deriving instance DecidableEq for TermRow

-- A replay accepts exactly the next constructor and its operands. Its result
-- advances one position, even when two consecutive writes contain equal rows.
def insert (writes : List Insertion) (row : TermRow Key) (s : Fin (writes.length + 1)) :
    Option (Key × Fin (writes.length + 1)) :=
  if h : s.val < writes.length then
    if writes[s.val].row = row then some (writes[s.val].key,⟨s.val+1,by omega⟩) else none
  else none

theorem returned {ws : List Insertion} (i : Fin ws.length) :
    insert ws ws[i].row i.castSucc = some (ws[i].key,i.succ) := by
  simp [insert,i.isLt,Fin.succ]

theorem exact_call {ws : List Insertion} {s t : Fin (ws.length+1)} :
    insert ws r s = some (k,t) ↔ ∃ i : Fin ws.length,
      s = i.castSucc ∧ t = i.succ ∧ r = ws[i].row ∧ k = ws[i].key := by
  constructor
  · unfold insert
    split
    · rename_i h
      split
      · rename_i same
        intro result
        cases result
        exact ⟨⟨s.val,h⟩,rfl,rfl,same.symm,rfl⟩
      · intro no; contradiction
    · intro no; contradiction
  · rintro ⟨i,rfl,rfl,rfl,rfl⟩
    exact returned i

theorem exhausted (ws : List Insertion) (r : TermRow Key) :
    insert ws r (Fin.last ws.length) = none := by simp [insert]

#print axioms returned
#print axioms exact_call
#print axioms exhausted
end Omega.Strengthening.Runtime.RecursiveInference.RecordedInsert
