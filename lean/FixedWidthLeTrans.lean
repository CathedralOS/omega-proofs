import Init.Data.UInt.Lemmas
import Init.Data.SInt.Lemmas

-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/UInt/Lemmas.lean#L87
-- https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/SInt/Lemmas.lean#L3242

theorem OmegaProofs.uint8LeTrans {x y z : UInt8} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  UInt8.le_trans hxy hyz
#print axioms OmegaProofs.uint8LeTrans

theorem OmegaProofs.uint16LeTrans {x y z : UInt16} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  UInt16.le_trans hxy hyz
#print axioms OmegaProofs.uint16LeTrans

theorem OmegaProofs.uint32LeTrans {x y z : UInt32} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  UInt32.le_trans hxy hyz
#print axioms OmegaProofs.uint32LeTrans

theorem OmegaProofs.int8LeTrans {x y z : Int8} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  Int8.le_trans hxy hyz
#print axioms OmegaProofs.int8LeTrans

theorem OmegaProofs.int16LeTrans {x y z : Int16} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  Int16.le_trans hxy hyz
#print axioms OmegaProofs.int16LeTrans

theorem OmegaProofs.int32LeTrans {x y z : Int32} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  Int32.le_trans hxy hyz
#print axioms OmegaProofs.int32LeTrans

theorem OmegaProofs.int64LeTrans {x y z : Int64} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  Int64.le_trans hxy hyz
#print axioms OmegaProofs.int64LeTrans
