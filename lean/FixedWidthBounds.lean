import Lean
import Init.Data.UInt.Lemmas
import Init.Data.SInt.Lemmas

open Lean

-- Assign each entire upstream declaration to its expected type before reporting its axioms.
local macro "order_theorem " carrier:ident " / " law:ident " : " sig:term : command => do
  let upstreamName := carrier.getId.eraseMacroScopes ++ law.getId.eraseMacroScopes
  let upstream := mkIdent (`_root_ ++ upstreamName)
  let wrapper := mkIdent (`OmegaProofs ++ upstreamName)
  `(section
      theorem $wrapper : $sig := @$upstream
      #check @$wrapper
      #print axioms $wrapper
    end)

local macro "signed_bounds " c:ident min:term:max max:term:max : command =>
  `(section
      order_theorem $c / minValue_le : ∀ (a : $c), $min ≤ a
      order_theorem $c / le_maxValue : ∀ (a : $c), a ≤ $max
      order_theorem $c / not_lt_minValue : ∀ {a : $c}, ¬a < $min
      order_theorem $c / not_maxValue_lt : ∀ {a : $c}, ¬$max < a
      order_theorem $c / le_minValue_iff : ∀ {a : $c}, a ≤ $min ↔ a = $min
      order_theorem $c / maxValue_le_iff : ∀ {a : $c}, $max ≤ a ↔ a = $max
    end)

local macro "unsigned_bounds " c:ident : command =>
  `(section
      order_theorem $c / zero_le : ∀ {a : $c}, 0 ≤ a
      order_theorem $c / not_lt_zero : ∀ {a : $c}, ¬a < 0
      order_theorem $c / lt_one_iff : ∀ {a : $c}, a < 1 ↔ a = 0
      order_theorem $c / le_zero_iff : ∀ {a : $c}, a ≤ 0 ↔ a = 0
      order_theorem $c / pos_iff_ne_zero : ∀ {a : $c}, 0 < a ↔ a ≠ 0
    end)

signed_bounds Int8 Int8.minValue Int8.maxValue
unsigned_bounds UInt8
example : Int8.minValue = -128 := by decide
example : Int8.maxValue = 127 := by decide

signed_bounds Int16 Int16.minValue Int16.maxValue
unsigned_bounds UInt16
example : Int16.minValue = -32768 := by decide
example : Int16.maxValue = 32767 := by decide

signed_bounds Int32 Int32.minValue Int32.maxValue
unsigned_bounds UInt32
example : Int32.minValue = -2147483648 := by decide
example : Int32.maxValue = 2147483647 := by decide

signed_bounds Int64 Int64.minValue Int64.maxValue
unsigned_bounds UInt64
example : Int64.minValue = -9223372036854775808 := by decide
example : Int64.maxValue = 9223372036854775807 := by decide
