import Lean
import Init.Data.UInt.Bitwise

open Lean

-- Instantiate each original declaration at its complete universal type.
local macro "mask_order " c:ident " / " law:ident " : " sig:term : command => do
  let name := c.getId.eraseMacroScopes ++ law.getId.eraseMacroScopes
  let upstream := mkIdent (`_root_ ++ name)
  let wrapper := mkIdent (`OmegaProofs ++ name)
  `(section
      theorem $wrapper : $sig := @$upstream
      #check @$wrapper
      #print axioms $wrapper
    end)

local macro "check_word " c:ident : command =>
  `(section
      example : (-1 : $c) = (0 : $c) - 1 := by simp
      mask_order $c / and_le_left : ∀ (x y : $c), x &&& y ≤ x
      mask_order $c / and_le_right : ∀ (x y : $c), x &&& y ≤ y
      mask_order $c / left_le_or : ∀ (x y : $c), x ≤ x ||| y
      mask_order $c / right_le_or : ∀ (x y : $c), y ≤ x ||| y
      mask_order $c / lt_add_one : ∀ (x : $c), x ≠ -1 → x < x + 1
      mask_order $c / and_lt_add_one : ∀ (x y : $c), y ≠ -1 → x &&& y < y + 1

      -- Zero operands refute strict AND and OR bounds. The same AND input
      -- refutes the altered successor bound even with its premise.
      example : (0 : $c) ≠ -1 ∧ ¬ ((0 : $c) &&& 0 < 0) := by decide
      example : ¬ ((0 : $c) < 0 ||| 0) := by decide
      example : (0 : $c) ≠ -1 ∧ ¬ ((0 : $c) + 1 < 0) := by decide
      -- At the maximum the successor wraps to zero and both strict bounds fail.
      example : ¬ ((-1 : $c) < -1 + 1) := by decide
      example : ¬ ((0 : $c) &&& -1 < (-1 : $c) + 1) := by decide
    end)

check_word UInt8
check_word UInt16
check_word UInt32
check_word UInt64
