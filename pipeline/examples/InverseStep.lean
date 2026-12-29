import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

theorem inverseStep {K : Type} [Field K] (u : K) (hu : u ≠ 0) (n : ℕ) :
    u ^ (-(n : ℤ)) - 1 = -(u ^ n)⁻¹ * (u ^ n - 1) := by
  rw [zpow_neg, zpow_natCast, neg_mul, mul_sub,
      inv_mul_cancel₀ (pow_ne_zero n hu), mul_one]
  ring
