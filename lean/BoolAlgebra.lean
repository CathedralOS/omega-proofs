import Init.Data.Bool

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Bool.lean#L173
theorem OmegaProofs.boolNotAnd (x y : Bool) :
    (!(x && y)) = (!x || !y) :=
  Bool.not_and x y

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Bool.lean#L176
theorem OmegaProofs.boolNotOr (x y : Bool) :
    (!(x || y)) = (!x && !y) :=
  Bool.not_or x y

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Bool.lean#L163
theorem OmegaProofs.boolAndOrDistribLeft (x y z : Bool) :
    ((x && (y || z))) = ((x && y) || (x && z)) :=
  Bool.and_or_distrib_left x y z

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Bool.lean#L164
theorem OmegaProofs.boolAndOrDistribRight (x y z : Bool) :
    (((x || y) && z)) = ((x && z) || (y && z)) :=
  Bool.and_or_distrib_right x y z

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Bool.lean#L166
theorem OmegaProofs.boolOrAndDistribLeft (x y z : Bool) :
    ((x || (y && z))) = ((x || y) && (x || z)) :=
  Bool.or_and_distrib_left x y z

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Bool.lean#L167
theorem OmegaProofs.boolOrAndDistribRight (x y z : Bool) :
    (((x && y) || z)) = ((x || z) && (y || z)) :=
  Bool.or_and_distrib_right x y z

-- Witnesses for the six false conclusions tested by the Omega runner.
example : (!(true && true)) ≠ true := by decide
example : (!(true || true)) ≠ true := by decide
example : (true && (false || false)) ≠ true := by decide
example : ((false || false) && true) ≠ true := by decide
example : (false || (true && true)) ≠ false := by decide
example : ((true && true) || false) ≠ false := by decide

#print axioms OmegaProofs.boolNotAnd
#print axioms OmegaProofs.boolNotOr
#print axioms OmegaProofs.boolAndOrDistribLeft
#print axioms OmegaProofs.boolAndOrDistribRight
#print axioms OmegaProofs.boolOrAndDistribLeft
#print axioms OmegaProofs.boolOrAndDistribRight
