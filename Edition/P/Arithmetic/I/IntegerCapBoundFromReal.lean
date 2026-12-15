/- Reading edition
Converts the real-parameter explicit cap bound into the integer-indexed cap count bound by
specializing ε to 1/(n+1) and taking the ceiling of the constant.
-/

module
public import P.Arithmetic.E.ExplicitLatticeCapCountingBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps

theorem integer_cap_from_real_holds : IntegerCapBoundFromReal := by
  intro m₀ hUniformEstimate5 n m hm r hr S hS hdiff
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbound := hUniformEstimate5 (1 / ((n : ℝ) + 1)) hε m hm r hr S hS hdiff
  have hFactorNonneg : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hceil : capCountConstant m₀ (1 / ((n : ℝ) + 1)) ≤ (⌈capCountConstant m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) := Nat.le_ceil _
  calc (S.card : ℝ)
      ≤ capCountConstant m₀ (1 / ((n : ℝ) + 1)) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hbound
    _ ≤ (⌈capCountConstant m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil hFactorNonneg

end ArithmeticCore.IntegralPointCounting2.SphereCaps
