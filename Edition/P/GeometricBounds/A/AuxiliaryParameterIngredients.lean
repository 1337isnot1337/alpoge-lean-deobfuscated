/- Reading edition
Packages previously established ratio data, admissible ratios, derivative estimates,
normalization bounds, and other ingredients into a single structure of auxiliary parameter
estimates.
-/

import P.GeometricBounds.U.UniformWeightPerturbationBounds
import P.GeometricBounds.P.PolynomialHeightBoundCalculus
import P.GeometricBounds.C.ConfigurationCoverAndEnergyFacts
import P.GeometricBounds.T.TripleWeightDifferenceCore
import P.GeometricBounds.A.AdmissibleSpecializationAssembly
import P.GeometricBounds.I.IndependentCoverSectionsInduction
import P.GeometricBounds.F.ForwardDifferenceGrowthEstimates
import P.GeometricBounds.U.UniformSectionDominationViaMonomials
import P.GeometricBounds.V.VolumeSlopeDualityReduction
import P.GeometricBounds.W.WeightedNormSectionBounds
import P.GeometricBounds.S.ScaledConfigurationImport
import P.GeometricBounds.V.VolumeApproximationViaDimensionBounds
import P.GeometricBounds.T.TowerGenusMassFiniteness
import P.GeometricBounds.G.GenericLineDegreeFromDifferences
import P.GeometricBounds.M.MonotonicityFromDirectionalDerivatives
import P.GeometricBounds.C.ConnectedDifferenceRootCover
import P.GeometricBounds.D.DirectionalDerivativeByDifferences
import P.GeometricBounds.L.LowerLengthReductionPullback
import P.GeometricBounds.S.SectionFamilyDomination
import P.GeometricBounds.E.EffectiveTwistsOnPulledSections
import P.GeometricBounds.P.PointSeparationAndVolumeBounds
import P.GeometricBounds.I.InductiveVanishingPointSelection
import P.GeometricBounds.T.ThreeWeightRecurrenceReduction
import P.GeometricBounds.T.TwistAtPointsDimensionStep
import P.GeometricBounds.R.RootTowerIndependenceAndDimension
import P.GeometricBounds.V.VolumeSlopeBoundUnderCoverChange
import P.GeometricBounds.A.AlphaVolumeAndSlopeBound
import P.GeometricBounds.C.CoordinateSupportsAndLocalLipschitz
import P.GeometricBounds.F.FinalHalfEnergyVolumeAssembly
import P.GeometricBounds.V.VolumeInvarianceUnderCoverChange
import P.GeometricBounds.V.VolumeUpperBoundOnFiniteCovers
import P.GeometricBounds.S.SectionGrowthVolumeCriteria
import P.GeometricBounds.V.VolumeHomogeneityAndEffectivity
import P.GeometricBounds.V.VolumeRegularityAndSlopeApproximation

namespace ArithmeticCore.MilnorWood2.Normalization2

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  ratioData := forward_difference_estimates
  base_estimate := tangent_solution_of_supports
  derivEstimate := monotone_of_directional_deriv_nonneg
  ratio_input := weight_perturbation_step
  lawExists := effective_twist_dimension_step
  normBound3 := volume_dimension_criteria_step
  slopeLower := volume_and_effectivity_step
  slopeUpper := volume_invariance_step
  common := common_refinement_step
  local_estimates := cover_volume_upper_bound_step
  closing_estimate := generic_line_degree_step
  slope_gap_input := alpha_volume_slope_step
  slopeGap := imported_volume_slope_step
  evaluation := weighted_mass_implication
  lower_estimate := section_family_domination_step
  evaluation_bound2 := weighted_section_growth_step
  ratioBound := volume_approximation_step
  finalBound2 := volume_lipschitz_monotonicity_step
  dual := dual_implication
  diamond := independent_cover_sections_step
  lowerBound := lower_length_reduction
  normEstimate := points_volume_step
  taylor_estimate := exists_points_step
  starBound := twist_at_points_step
  auxiliary_exists := configuration_facts_step
  star := square_step_implication
  star_input := difference_root_cover_step
  star_consequence := tower_dimension_with_roots_step
  deep := admissible_specialization_step
  deep_bound := tower_genus_step
  core := core_implication
  betweenEstimate := scaled_import_step
  limit := homogeneous_derivative_step
  positivity := recurrence_threshold_reduction

end ArithmeticCore.MilnorWood2.Normalization2
