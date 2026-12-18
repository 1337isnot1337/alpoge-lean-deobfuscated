/- Reading edition
Combines a weighted copy family construction with imported inputs to prove that family
heights lie below any valid height bound. Also shows that a genus zero four-point moduli
height exists.
-/

import P.Curves.M.MainResultAssembly
import P.Curves.D.DerivationChainRuleInLaurentSeries
import P.Curves.V.ValuationDataFromSlopeBound
import P.Curves.M.MonomialDominanceRadius
import P.Curves.F.FinitePlaceIntegerScaling
import P.Curves.U.UniformTwistedPowerCovers
import P.Curves.M.MonomialDominanceSlopeBound
import P.Curves.T.ThreePointedGenusZeroBaseChange
import P.Curves.P.PropertyTransferAlongFieldEmbedding
import P.Curves.M.MonicPoleDegreeBounds
import P.Curves.L.LaurentCoefficientEmbeddingTransfer
import P.Curves.R.RationalCoefficientFromSingles
import P.Curves.M.MarkedHeightPlaceSumBound
import P.Curves.L.LineEstimateToPointBound
import P.Curves.L.LargePrimeSeriesAssembly
import P.Curves.S.ShiftedValuationSpaceRanks

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 ShiftChainCondition

theorem importedWeilOfDiscs : WeilOfDiscs2 :=
  have b := MainAssembly.copy_family_assembly WeightedCopyFamily.weighted_copy_steps weighted_copy_family_properties
  have hBound := large_prime_series_step_proof b (uniform_coordinate_approximation b) monic_pole_degree_bound transfer_along_field_embedding derivation_chain_rule_holds
    (valuation_data_of_slope_bound (slope_bound_of_monomial_dominance monomial_dominance_exists))
  have hSpec := MainAssembly.ultraproduct_height_inputs.minorData b
  section_height_bound_of_cells
    (marked_height_inequality b (base_change_expansion_proof second_effective_companion (closure_base_change_of_finite_orbits second_effective_companion))
      (curve_geometry_inputs.theta5 second_effective_companion b.powers b.chain)
      (curve_geometry_inputs.lambdaData second_effective_companion b.powers b.chain b.local_parameter_exists
        (curve_geometry_inputs.kappa44 second_effective_companion b.powers b.chain b.local_parameter_exists))
      (twisted_form_step_proof b (Approximation3.plane_model_from_cells Genus2.LaurentFiltrations.gradedFamily) Approximation3.convergent_laurent_algebra StepBounds.LocalGermData.pointed_differential_steps.clear hBound))
    (line_estimate_implies_point_bound b (rational_coefficient_step_proof b Approximation3.convergent_laurent_algebra hBound)) (uniform_height_bound_of_gauge b)
    (shift_chain_of_prerequisites b hSpec (MainAssembly.ultraproduct_height_inputs.rankCondition b hSpec
      (MainAssembly.ultraproduct_height_inputs.minorRank b (MainAssembly.ultraproduct_height_inputs.infinitesimalActionMinor b) hSpec)) (MainAssembly.ultraproduct_height_inputs.stabilizerData b))

theorem importedPsiFibre : GenusZeroFourPointHeightExists := three_point_family_of_auxiliary_data weighted_copy_family_properties WeightedCopyFamily.weighted_copy_steps importedSplittingProperties

end ArithmeticCore.SmoothCurveData
