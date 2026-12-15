/- Reading edition
Proves that an integer cap count bound with constant function K remains valid for any
pointwise larger constant function, by monotonicity of the right-hand side.
-/

module
public import P.Arithmetic.S.SphereCapCountingSetup

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps

theorem cap_count_mono_holds : CapCountMono := by
  intro K K' hle hK n m hm r hr S hS hdiff
  have hFactorNonneg : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hcast : (K n : ℝ) ≤ (K' n : ℝ) := by exact_mod_cast hle n
  calc (S.card : ℝ)
      ≤ (K n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hK n m hm r hr S hS hdiff
    _ ≤ (K' n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast hFactorNonneg

end ArithmeticCore.IntegralPointCounting2.SphereCaps
