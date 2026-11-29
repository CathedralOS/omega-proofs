import Init.Data.UInt.Lemmas
import Init.Data.SInt.Lemmas

-- UInt/Lemmas.lean:89 generates the unsigned theorems. SInt/Lemmas.lean:3253–3260 gives the signed ones.
-- The bare upstream constants must have these entire types, including both strict premises.

theorem OmegaProofs.uint8LtTrans :
    ∀ {x y z : UInt8}, x < y → y < z → x < z :=
  @UInt8.lt_trans
#print axioms OmegaProofs.uint8LtTrans

theorem OmegaProofs.uint16LtTrans :
    ∀ {x y z : UInt16}, x < y → y < z → x < z :=
  @UInt16.lt_trans
#print axioms OmegaProofs.uint16LtTrans

theorem OmegaProofs.uint32LtTrans :
    ∀ {x y z : UInt32}, x < y → y < z → x < z :=
  @UInt32.lt_trans
#print axioms OmegaProofs.uint32LtTrans

theorem OmegaProofs.uint64LtTrans :
    ∀ {x y z : UInt64}, x < y → y < z → x < z :=
  @UInt64.lt_trans
#print axioms OmegaProofs.uint64LtTrans

theorem OmegaProofs.int8LtTrans :
    ∀ {x y z : Int8}, x < y → y < z → x < z :=
  @Int8.lt_trans
#print axioms OmegaProofs.int8LtTrans

theorem OmegaProofs.int16LtTrans :
    ∀ {x y z : Int16}, x < y → y < z → x < z :=
  @Int16.lt_trans
#print axioms OmegaProofs.int16LtTrans

theorem OmegaProofs.int32LtTrans :
    ∀ {x y z : Int32}, x < y → y < z → x < z :=
  @Int32.lt_trans
#print axioms OmegaProofs.int32LtTrans

theorem OmegaProofs.int64LtTrans :
    ∀ {x y z : Int64}, x < y → y < z → x < z :=
  @Int64.lt_trans
#print axioms OmegaProofs.int64LtTrans
