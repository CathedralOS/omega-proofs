import PsiParallelSafety

namespace Omega.Synchronization.Parallel
open Omega.Synchronization.Psi

structure Call where
  code : ByteArray
  entry : UInt32
  address : UInt32

def dispatch (arch : Arch) (t : Nested.Thread) : Option Call :=
  (request t).map fun q =>
    ⟨⟨(primitive arch q.kind).toArray⟩, (slot q.kind).toUInt32, q.addr.toUInt32⟩

-- The error sentinel is outside the image of both possible cell values.
inductive Decision where
  | failed
  | retry
  | advance (next : Nested.Thread)

def decideReply (t : Nested.Thread) (deliver : Bool) (result : UInt32) : Decision :=
  if result > 1 then .failed
  else match respond t deliver (result == 1) with
    | none => .retry
    | some u => .advance u

theorem error_rejected (t : Nested.Thread) (d : Bool) (r : UInt32) (bad : 1 < r) :
    decideReply t d r = .failed := by simp [decideReply, bad]

variable {n : Nat} {env : V3.AdmittedEnvironment} {a : Artifact} {s : State n}
variable {i : Fin n}

-- Follow the actual conversion through UInt32, the byte array and
-- the offset calculation before connecting the call to the ISA.
theorem dispatch_exact (path : Reachable env a s) {c : Call}
    (asked : dispatch a.arch (view s i) = some c) :
    ∃ q, request (view s i) = some q ∧ valid q ∧
      c.address.toNat = q.addr ∧ c.entry.toNat = slot q.kind ∧
      c.code.data.toList = (a.linked.drop (c.entry.toNat * 12)).take 12 ∧
      ∀ samples r, let old := samples (instant a.arch q.kind)
        execute a.arch samples 4 0 c.code.data.toList r =
          some ([expectedAccess a.arch q.kind old], word old) := by
  obtain ⟨q, req, eq⟩ := Option.map_eq_some_iff.mp asked
  subst c
  have good := valid_request ((refinement path).ids i) req
  have bounded : q.addr < 2^32 := by
    rcases good with h|h <;> omega
  have entry : (slot q.kind).toUInt32.toNat = slot q.kind := by cases q.kind <;> rfl
  refine ⟨q, req, good, ?_, entry, ?_, ?_⟩
  · simp [Nat.toUInt32, Nat.mod_eq_of_lt bounded]
  · simp only [entry, (execution_admitted path).2.2.1, fetch]
  · simpa only [List.toList_toArray] using linearization a.arch q.kind

theorem reply_exact (path : Reachable env a s) (i : Fin n) (d : Bool) :
    decideReply (view s i) d (if observed s.mem.cells (view s i) then 1 else 0) =
      match Nested.next? (view s) i d with
      | none => Decision.retry
      | some t => Decision.advance t := by
  rw [← attempt_exact path]
  unfold attempt
  cases observed s.mem.cells (view s i) <;> simp [decideReply]

#print axioms error_rejected
#print axioms dispatch_exact
#print axioms reply_exact

end Omega.Synchronization.Parallel
