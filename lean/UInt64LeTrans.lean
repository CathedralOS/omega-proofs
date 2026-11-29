import Init.Data.UInt.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/UInt/Lemmas.lean#L87
-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/UInt/Lemmas.lean#L263
theorem OmegaProofs.uint64LeTrans {x y z : UInt64} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  UInt64.le_trans hxy hyz

-- Both hypotheses hold at 1, 1, 1, while the stricter conclusion fails.
example : (1 : UInt64) ≤ 1 ∧ (1 : UInt64) ≤ 1 ∧ ¬ ((1 : UInt64) < 1) := by decide

-- The saved proof is also checked against the reversed conclusion at the receiver.
example : (0 : UInt64) ≤ 1 ∧ (1 : UInt64) ≤ 2 ∧ ¬ ((2 : UInt64) ≤ 0) := by decide

#print axioms OmegaProofs.uint64LeTrans
