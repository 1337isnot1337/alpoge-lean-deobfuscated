/- Reading edition
Combines dyadic parameter estimates with an auxiliary construction to obtain a box basis
degree bound and supplies a companion estimate.
-/

import P.SpecialPoints.A.AnalyticChartAndGrowthStatements
import P.SpecialPoints.P.PeriodicFourierApproximation
set_option autoImplicit false
namespace PureShimuraBounds2.HeightSizeComparisons.BoxBasisDegreeBounds

theorem auxiliary_bound_of_function_estimate : LocalIntegrality2 := fun _ L f B hf hb => exists_poly_approx_periodic L f B hf hb

theorem one2 : PolynomialReproductionWithDecay := fun n K => by
  obtain ⟨m0, m1, hFirstParamBound, hSecondParamBound, hMul⟩ := auxiliary_bounds_le_square n K
  obtain ⟨p, h1, h2, h3⟩ := exists_polynomial_reproduction_with_decay n K (power_factorial_exp_bounds_self_pow m0) m1 hFirstParamBound hSecondParamBound hMul
  refine ⟨p, h1, h2, fun g B hd h0 hb z hz hr => ?_⟩
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0 (by simp) (by simp; positivity))
  have hq : ((((n + K + 9) ^ 2) ^ (n + K + 9) ^ 2 : ℕ) : ℝ) ^ 13 ≤ (slotDegree 3 (n + K + 9) : ℕ) := by
    rw [← Nat.cast_pow, Nat.cast_le]; exact pow_thirteen_le_triple_exp (by omega)
  obtain ⟨h4, h5⟩ := h3 g B hd.differentiableOn h0 hb z hz hr
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right hq hB),
    h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hB) (Real.exp_pos _).le)⟩

end PureShimuraBounds2.HeightSizeComparisons.BoxBasisDegreeBounds
