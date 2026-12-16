/- Reading edition
Combines chart reduction, uniform chart estimates and coordinate bounds to obtain a global
growth condition at the iterated scale.
-/

import P.SpecialPoints.E.ExponentialChartFactorization

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds
open PureShimura2 PureShimura2.Datum2 Matrix Complex Metric K Function
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open H (modularAction)
variable {F : ℕ → ℕ} {S : Scheme2} (idealUnit : N.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hResidueLift2 : EntrywiseAnalyticAt.SideFactorFamily) (g : GroundRelation F)

include idealUnit cn hResidueLift2 g

theorem tagCoordMap (hAnalytic29 : ThetaModularProducts F) (cN : scaleFactor5 F) (co : ProjectiveThetaImageInvariance F) : growthEstimate2 (hxPolar F) := fun D R b s l k f σ h m y hy => by
  obtain ⟨γ, i, a, hGammaSpec, q⟩ := hAnalytic29.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a hGammaSpec
  have u := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i
  have hSystemBound := (n.sys y hy γ u q).trans (linear_le_growth (le_iterate_of_levelPowerOperator g s 2))
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, -, hThetaSpec, e⟩ := exists_cusp_expansion idealUnit cn hResidueLift2 n (le_iterate_of_levelPowerOperator g s 2) (le_iterate_of_levelPowerOperator g s 6) hx h fun y u => m y (boundedSet_mono (iterate_le_of_scale_le g l) u)
  have hHeightBound := (matrix_point_norm_two_sided n hx im).1.trans (growth_comp_le ((norm_imaginary_vector_le t).trans (((n.ht x hx t t0 _ tr).2.trans (linear_le_growth (le_iterate_of_levelPowerOperator g s 2))).trans
    (growth_comp_le hSystemBound (le_iterate_of_levelPowerOperator g s 6)))) (le_iterate_of_levelPowerOperator g s 10))
  replace hThetaSpec := (hThetaSpec _ (chartExponential_mem_closedBall im)).1
  replace e := e _ _ im tr
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have hLowerLeNorm : blockMinGram D y ≤ ‖D.idx5 (domainActionMatrix D γ) y‖ := (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖D.idx5 (domainActionMatrix D γ) y‖, (c0 y hy).1, (c0 y hy).2.1, (c0 _ tr.1).2.1, (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn u hy).2.2]) (norm_nonneg _)).2
  have c1 : (1 : ℝ) ≤ (F^[6] R : ℕ) := Nat.one_le_cast.2 (le_iterate_of_levelPowerOperator g s 6)
  have hSigmaNonneg : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans hThetaSpec)
  have p := @growth_pos (F^[2] R) _ _ y
  have p' := @growth_pos (F^[10] R) _ _ y
  rw [h.2 γ i y hy, norm_mul, norm_pow, mul_comm] at e
  calc _ ≤ _ := tensorPow_le (k := k) (((co.at g s 0 2).1 y hy).2.1.trans (mul_le_mul_of_nonneg_left hLowerLeNorm p.le)) (norm_nonneg (f y))
    _ ≤ σ * (F^[6] R : ℕ) ^ k * bracket2 (F^[10] R) y ^ k * bracket2 (F^[2] R) y ^ k := by rw [domainActionMatrix, e]; gcongr
    _ = σ * ((F^[6] R : ℕ) * bracket2 (F^[10] R) y * bracket2 (F^[2] R) y) ^ k := by ring
    _ ≤ σ * bracket2 b y ^ k := by
      gcongr
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (natCast_le_growth (le_iterate_of_levelPowerOperator g s 6)) p'.le).trans (growth_mul_le (le_iterate_of_levelPowerOperator g s 11))) p.le).trans
        (growth_mul_le ((le_iterate_of_levelPowerOperator g s 12).trans (iterate_le_of_scale_le g l)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_growth k.le_succ) hSigmaNonneg

end PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds
