/- Reading edition
Combines scale growth and frame lifts to construct plain limit data, then assembles prime
selection, coordinate estimates and moment bounds into Frobenius system existence and
limit laws.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements

noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

theorem plain_limit_data_of_lifts_and_growth (hE : plainLimitDataFromFrameLifts) (hL : frameLiftsFromParameters) (hA : growthBoundsFromScaleThreshold) : plainLimitDataAboveThreshold := by
  intro A d c₀ M hc hM n J hIndexJ
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J hIndexJ
  have m1 : n ≤ hWMeasurable M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have hMeasureEq2 : 10 ≤ hWMeasurable M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have hBound2_2 : M ≤ hWMeasurable M n := le_max_right _ _
  have hMul2 : (2 : ℝ) ≤ (hWMeasurable M n : ℝ) := by exact_mod_cast (show 2 ≤ hWMeasurable M n by omega)
  have hStep : c₀ ≤ (hWMeasurable M n : ℝ) := hM.trans (by exact_mod_cast hBound2_2)
  have lifts := hL d c₀ hc n 10 (hWMeasurable M n) (exponentialParameterOffset M n) (hEq7 n) 2 J le_rfl m1 hMeasureEq2 hMul2 hStep le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (exponentialParameterOffset M n) (parameterProductMaximum M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show ten_pow_eight_le_T ≤ Real.log W.J
  rw [hW]
  exact h0

theorem good_system_of_prime_estimates (h : FrobeniusDataOfScaleEstimates) (i : primeCountToIntervalSelection) (ii : CoordApproximationOfCertificate) (hIntermediateInput : GramBoundsOfFiberIdentityEstimate) (lift2 : PrimeIntervalZetaLaws) (k : AckermannAndIntervalFirstMomentBounds)
    (w : primeCountLowerBound) (l : CenteredCoordApproxCertificateExistence) (c : fiberIdentityGramEstimate) : FrobeniusDataOfPrescribedSizes :=
  h (i w) (ii l) (hIntermediateInput c) lift2 k

theorem assemble_limit_estimate_laws (b1 : linearApproachMonotonicity) (b2 : linearApproachProduct) (first_index_card_le_two_pow_T : linearApproachSum) (first_construction_cost_le_size : linearApproachPower) (first_size_le_two_pow_T : linearApproachSquareRoot) (hFirstBound : linearApproachNatCast) (hSecondBound : linearApproachFiniteSum)
    (m1 : mostPrimesMonotonicity) (hMeasureEq2 : mostPrimesConjunction) (hBound2_2 : mostPrimesFiniteIntersection) (hMul2 : mostPrimesExistence) (hStep : mostPrimesOfUniversal) (hKeyAux : mostPrimesOfLogWeightedBound)
    (hMemPow : mostPrimesUnitCriterion) (hWLowerBound : plainLimitDataFromFrameLifts) (two_mul_dist_le_of_geodesics : frameLiftsFromParameters) (hMul7 : growthBoundsFromScaleThreshold) (relativeMass : FrobeniusDataOfScaleEstimates) (l1 : CenteredCoordApproxCertificateExistence)
    (routing_lower_bound : fiberIdentityGramEstimate) (routing_index_count_le_two_pow_T : primeCountLowerBound) (routing_cost_le_q_mul_overflow : AckermannAndIntervalFirstMomentBounds) (e1 : primeCountToIntervalSelection) (e2 : CoordApproximationOfCertificate) (hExpEqPow2 : GramBoundsOfFiberIdentityEstimate) (hPenaltyBound : PrimeIntervalZetaLaws)
    (exists_bezout_on_zero_locus : frobeniusParameterErrorBounds) : limitEstimateLaws :=
  ⟨b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size, first_size_le_two_pow_T, hFirstBound, hSecondBound, m1, hMeasureEq2, hBound2_2, hMul2, hStep, hKeyAux, hMemPow, plain_limit_data_of_lifts_and_growth hWLowerBound two_mul_dist_le_of_geodesics hMul7, good_system_of_prime_estimates relativeMass e1 e2 hExpEqPow2 hPenaltyBound routing_cost_le_q_mul_overflow routing_index_count_le_two_pow_T l1 routing_lower_bound, exists_bezout_on_zero_locus⟩

end ArithmeticCore.E
