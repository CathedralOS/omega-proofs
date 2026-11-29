import VariableWrites
import ArenaAllocationLog

namespace Omega.Strengthening.Runtime.ArenaTransforms
open ArenaGrants StoredGraph BetaReadback
variable {read : Reader}

-- The result consumed by application already carries the two physical input
-- reads and the physical result read needed by the normalizer.
theorem physical_of_event {e : Event} (ok : e.Valid read) :
    PhysicalReplace read e.body e.argument e.result := by
  obtain ⟨_,_,_,_,inputs,output,ran⟩ := ok
  exact physical_replace inputs output ran

-- The converse requires represented inputs. PhysicalReplace itself quantifies
-- only over successful reads and can hold when a stale input has no row.
theorem event_iff_physical {e : Event} (body : Reads read e.body B) (arg : Reads read e.argument x) :
    e.Valid read ↔ PhysicalReplace read e.body e.argument e.result := by
  refine ⟨physical_of_event,fun mapped => Event.at_session (B:=B) (x:=x) ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨follows_iff.mpr body,follows_iff.mpr arg⟩,follows_iff.mpr (mapped _ _ body arg)⟩

-- Use the entry view for both operands and the returned view for the result.
-- The raw equation is also checked by the extracted Rust remapping worklist.
-- A later session can keep using all three generational handles.
theorem substitution_rows {entry returned session : Reader} {e : Event}
    (inputs : Keeps entry session) (output : Keeps returned session)
    (body : Reads entry e.body B) (arg : Reads entry e.argument x)
    (result : Reads returned e.result (replace 0 x B)) : e.Valid session := by
  refine ⟨entry,returned,B,x,inputs,output,?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨follows_iff.mpr body,follows_iff.mpr arg⟩,follows_iff.mpr result⟩

-- treeAt unfolds the reindexed ordinary arena, including all descendants
-- and repeated operands. Equality checks the actual returned handle's tree.
theorem substitution_at {v : View ids} (live : reindex read ids = some v)
    (b x k : Fin ids.length) :
    (Event.mk ids[b.val] ids[x.val] ids[k.val]).Valid read ↔
      treeAt (v.graph []) k = replace 0 (treeAt (v.graph []) x) (treeAt (v.graph []) b) := by
  have body := view_reads live [] b
  have arg := view_reads live [] x
  have result := view_reads live [] k
  constructor
  · intro ok
    exact unique_read result (physical_of_event ok _ _ body arg)
  · intro mapped
    rw [mapped] at result
    exact substitution_rows (fun _ _ h => h) (fun _ _ h => h) body arg result

-- A variable lookup passes cutoff zero and the checked distance index+1 to
-- Rust shift. returnedTree is generated from those physical writer operands.
def lift_rows {entry returned session : Reader} {index : Nat}
    (inputs : Keeps entry session) (output : Keeps returned session)
    (storedRow : Reads entry stored raw) (result : Reads returned k (shift 0 (index+1) raw)) :
    VariableWrites.Return session index stored k where
  entry := entry
  final := returned
  raw := raw
  inputsKept := inputs
  resultKept := output
  observed := Bool.and_eq_true_iff.mpr ⟨follows_iff.mpr storedRow,follows_iff.mpr result⟩

theorem lift_at {v : View ids} (live : reindex read ids = some v)
    (index : Nat) (stored result : Fin ids.length) :
    Nonempty (VariableWrites.Return read index ids[stored.val] ids[result.val]) ↔
      treeAt (v.graph []) result = shift 0 (index+1) (treeAt (v.graph []) stored) := by
  have input := view_reads live [] stored
  have output := view_reads live [] result
  constructor
  · rintro ⟨ret⟩
    have checked := Bool.and_eq_true_iff.mp ret.observed
    have actual := retain ret.inputsKept (follows_iff.mp checked.1)
    have changed := retain ret.resultKept (follows_iff.mp checked.2)
    rw [unique_read actual input] at changed
    exact unique_read output changed
  · intro mapped
    rw [mapped] at output
    exact ⟨lift_rows (fun _ _ h => h) (fun _ _ h => h) input output⟩

-- Matching the observed call once supplies the application result. The same
-- replay feeds head reduction using physical_of_event or BetaReadback.replay_reads.
theorem replay_event {events : σ → Option (Event × σ)}
    (valid : ∀ s e next, events s = some (e,next) → e.Valid read)
    (returned : replay events b x s = some (k,last)) : (Event.mk b x k).Valid read := by
  cases logged : events s with
  | none => simp [replay,logged] at returned
  | some pair =>
    obtain ⟨e,next⟩ := pair
    by_cases chosen : b = e.body ∧ x = e.argument
    · obtain ⟨rfl,rfl⟩ := chosen
      simp [replay,logged] at returned
      obtain ⟨rfl,rfl⟩ := returned
      exact valid s e _ logged
    · simp [replay,logged,chosen] at returned

section
open RecursiveInference
variable {a : ArenaOperations σ} (receipt : ArenaAllocationLog.Receipt a limit read ids)

private theorem prefixKeeps (s : σ) :
    Keeps (receipt.log.atHeap limit (receipt.position s).val).read read :=
  fun _ _ row => receipt.retained (s:=s) row

theorem replace_from_log {s next : σ}
    (observed : ∃ B x, checked (receipt.log.atHeap limit (receipt.position s).val).read
      (receipt.log.atHeap limit (receipt.position next).val).read b arg k B x = true) :
    (Event.mk b arg k).Valid read ∧ PhysicalReplace read b arg k := by
  obtain ⟨B,x,ok⟩ := observed
  have valid : (Event.mk b arg k).Valid read :=
    ⟨_,_,B,x,prefixKeeps receipt s,prefixKeeps receipt next,ok⟩
  exact ⟨valid,physical_of_event valid⟩

theorem lift_from_log {s next : σ}
    (observed : ∃ raw, VariableWrites.checked (receipt.log.atHeap limit (receipt.position s).val).read
      (receipt.log.atHeap limit (receipt.position next).val).read i b k raw = true) :
    k ∈ ids ∧ Nonempty (VariableWrites.Return read i b k) := by
  obtain ⟨raw,ok⟩ := observed
  have represented := retain (prefixKeeps receipt next) (follows_iff.mp (Bool.and_eq_true_iff.mp ok).2)
  exact ⟨read_mem (fun h => receipt.covered h) represented,
    ⟨⟨_,_,raw,prefixKeeps receipt s,prefixKeeps receipt next,ok⟩⟩⟩
end

#print axioms physical_of_event
#print axioms event_iff_physical
#print axioms substitution_at
#print axioms lift_at
#print axioms replay_event
#print axioms replace_from_log
#print axioms lift_from_log
end Omega.Strengthening.Runtime.ArenaTransforms
