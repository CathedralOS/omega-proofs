import Lean
import Init.Data.SInt.Lemmas
import Init.Data.UInt.Lemmas

open Lean

-- The two result guarantees of the Omega machine give the graph of this conditional.
private theorem conditional_graph {α : Type} (p : Prop) [Decidable p] (left right result : α) :
    (result = if p then left else right) ↔ ((p → result = left) ∧ (¬p → result = right)) := by
  by_cases h : p <;> simp [h]

local macro "word_min_max " carrier:ident : command => do
  let name := carrier.getId.eraseMacroScopes
  let low := mkIdent (`OmegaProofs ++ name ++ `min_def)
  let high := mkIdent (`OmegaProofs ++ name ++ `max_def)
  let sourceLow := mkIdent (`_root_ ++ name ++ `min_def)
  let sourceHigh := mkIdent (`_root_ ++ name ++ `max_def)
  `(section
      theorem $low {a b : $carrier} : min a b = if a ≤ b then a else b := @$sourceLow a b
      theorem $high {a b : $carrier} : max a b = if a ≤ b then b else a := @$sourceHigh a b
      #check @$low
      #print axioms $low
      #check @$high
      #print axioms $high
      example : min (0 : $carrier) 1 ≠ 1 ∧ min (1 : $carrier) 0 ≠ 1 := by decide
      example : max (0 : $carrier) 1 ≠ 0 ∧ max (1 : $carrier) 0 ≠ 0 := by decide
    end)

word_min_max UInt8
word_min_max UInt16
word_min_max UInt32
word_min_max UInt64
word_min_max Int8
word_min_max Int16
word_min_max Int32
word_min_max Int64
