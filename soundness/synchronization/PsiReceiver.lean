import PsiSourceDigest

namespace Omega.Synchronization.Compiler.Receiver

-- Compare the complete retained files. The choice of approved lock must
-- be made by the host independently of both the image and the receipt.
structure Snapshot where
  image : ByteArray
  identity : ByteArray
  dispatch : ByteArray
  vm : ByteArray
  deriving DecidableEq

def check (direct saved : Snapshot) (lock approved receipt : ByteArray) : Bool :=
  decide (direct = saved) && decide (saved.identity.size = 66) &&
  decide (approved.size = 32) && decide (approved = SourceDigest.digest lock) &&
  decide (receipt = saved.identity ++ approved)

theorem exact {direct saved : Snapshot} {lock approved receipt : ByteArray}
    (ok : check direct saved lock approved receipt = true) :
    direct = saved ∧ saved.identity.size = 66 ∧ approved.size = 32 ∧
    approved = SourceDigest.digest lock ∧ receipt = saved.identity ++ approved := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ok.1.2, ok.2⟩

-- The same independent provider check applies to both installations.
-- This does not authenticate a host, or establish execution from a record.
theorem transfer {direct saved : Snapshot} {lock approved receipt : ByteArray}
    (ok : check direct saved lock approved receipt = true) {review : Snapshot → Prop}
    (direct_ok : review direct) : review saved := by
  rw [← (exact ok).1]
  exact direct_ok

#print axioms exact
#print axioms transfer
end Omega.Synchronization.Compiler.Receiver
