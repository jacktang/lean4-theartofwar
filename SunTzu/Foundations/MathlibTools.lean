import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SunTzu.MathlibTools

/-!
Smoke test for the Mathlib-based library. The core library `SunTzu` does not
import Mathlib; modules here (probability, beliefs, dynamic programming) do.
This file only checks that the tools the later chapters need are available:
`ring`, `linarith`/`nlinarith`, `ℚ` and finite sums.
-/

/-- Nonlinear arithmetic that needed a hand-written case analysis in the core
library (`front_key` in Chapter 6) is a one-liner here. -/
theorem mixing_identity (a b c d : ℚ) :
    (a + b) * (c - d) + (a - b) * (c + d) = 2 * (a * c - b * d) := by
  ring

theorem product_nonneg_of_same_sign (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b := by
  nlinarith

/-- A rational-weighted average lies between its endpoints. -/
theorem average_between (x y p : ℚ) (hxy : x ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ≤ p * y + (1 - p) * x ∧ p * y + (1 - p) * x ≤ y := by
  constructor <;> nlinarith

/-- Finite sums over `ℚ` behave as expected. -/
theorem sum_range_three : (∑ i ∈ Finset.range 3, (i : ℚ)) = 3 := by
  simp [Finset.sum_range_succ]
  norm_num

end SunTzu.MathlibTools
