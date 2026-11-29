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

local macro "check_order " c:ident : command =>
  `(section
      order_theorem $c / le_rfl : ∀ {x : $c}, x ≤ x
      order_theorem $c / zero_lt_one : (0 : $c) < 1
      order_theorem $c / not_le : ∀ {x y : $c}, ¬x ≤ y ↔ y < x
      order_theorem $c / not_lt : ∀ {x y : $c}, ¬x < y ↔ y ≤ x
      order_theorem $c / le_refl : ∀ (x : $c), x ≤ x
      order_theorem $c / lt_irrefl : ∀ {x : $c}, ¬ x < x
      order_theorem $c / le_of_eq : ∀ {x y : $c}, x = y → x ≤ y
      order_theorem $c / le_of_lt : ∀ {x y : $c}, x < y → x ≤ y
      order_theorem $c / ne_of_lt : ∀ {x y : $c}, x < y → x ≠ y
      order_theorem $c / lt_asymm : ∀ {x y : $c}, x < y → ¬ y < x
      order_theorem $c / le_antisymm : ∀ {x y : $c}, x ≤ y → y ≤ x → x = y
      order_theorem $c / lt_of_le_of_lt : ∀ {x y z : $c}, x ≤ y → y < z → x < z
      order_theorem $c / lt_of_lt_of_le : ∀ {x y z : $c}, x < y → y ≤ z → x < z
      order_theorem $c / lt_of_le_of_ne : ∀ {x y : $c}, x ≤ y → x ≠ y → x < y
      order_theorem $c / le_total : ∀ (x y : $c), x ≤ y ∨ y ≤ x
      order_theorem $c / lt_or_lt_of_ne : ∀ {x y : $c}, x ≠ y → x < y ∨ y < x
      order_theorem $c / lt_or_le : ∀ (x y : $c), x < y ∨ y ≤ x
      order_theorem $c / le_or_lt : ∀ (x y : $c), x ≤ y ∨ y < x
      order_theorem $c / lt_or_eq_of_le : ∀ {x y : $c}, x ≤ y → x < y ∨ x = y
      order_theorem $c / lt_iff_le_and_ne : ∀ {x y : $c}, x < y ↔ x ≤ y ∧ x ≠ y
      order_theorem $c / le_iff_lt_or_eq : ∀ {x y : $c}, x ≤ y ↔ x < y ∨ x = y
      order_theorem $c / le_antisymm_iff : ∀ {x y : $c}, x = y ↔ x ≤ y ∧ y ≤ x
    end)

check_order UInt8
check_order UInt16
check_order UInt32
check_order UInt64
check_order Int8
check_order Int16
check_order Int32
check_order Int64
