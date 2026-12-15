/- Reading edition
Chains characteristic p division bounds, Witt vector lifting, norm and compatibility
results with archimedean inputs and a uniform prime selection hypothesis to prove the
eventual frame height upper bound.
-/

module
public import P.AbelianHeights.A.ArchimedeanChartAssembly
public import P.AbelianHeights.P.PrimitiveElementHeightEncoding
public import P.AbelianHeights.S.SeparatedPrimitiveIntegerExistence
public import P.AbelianHeights.B.BalancedScalingUniformConstant
public import P.AbelianHeights.B.BoundedPowerBezoutCoefficients
public import P.AbelianHeights.B.BoundedBezoutPower
public import P.AbelianHeights.P.PowerBasisCoefficientBounds
public import P.AbelianHeights.W.WittVectorLiftOfConePoints
public import P.AbelianHeights.W.WeightedConeEvaluationHeightBound
public import P.AbelianHeights.N.NormalizedPowerBasisCoordinateHeights
public import P.AbelianHeights.T.TransitionEncodingFromPowerBasisHeights
public import P.AbelianHeights.R.RelativeDiscriminantGrowthBound
public import P.AbelianHeights.N.NormRatioNumeratorLowerBound
public import P.AbelianHeights.C.ConeHeightBound
public import P.AbelianHeights.W.WittPolynomialEliminationBound
public import P.AbelianHeights.W.WittCertificatesHeightBound
public import P.AbelianHeights.W.WeightedConeIntegralityBound
public import P.AbelianHeights.S.SmallPrimitiveElementBoundedIndex
public import P.AbelianHeights.W.WittAtlasPolynomialSplitting
public import P.AbelianHeights.W.WittPolynomialRootNormFormula
public import P.AbelianHeights.C.ChartRootProductsFromResidueInvariance
public import P.AbelianHeights.R.RationalBezoutEncodingData
public import P.AbelianHeights.C.ChartNormRatioFromCoefficientHeights
public import P.AbelianHeights.C.ConeHeightEstimateAssembly
public import P.AbelianHeights.E.ExceptionalPrimesViaHeightEstimates
public import P.AbelianHeights.L.LocalEncodingFromPowerBasisCoordinates
public import P.AbelianHeights.D.DegreeUniformTupleScalingBound
public import P.AbelianHeights.R.RelativeProjectiveHeightInvariance
public import P.AbelianHeights.W.WittChartRootResidueInvariance
public import P.AbelianHeights.U.UniformVanishingFromEliminationInputs
public import P.AbelianHeights.C.CotangentEquationIdealSaturation
public import P.AbelianHeights.F.FrobeniusRelationExistence
public import P.AbelianHeights.E.EventualAtlasEvaluationNonvanishing
public import P.AbelianHeights.W.WittWeightedHeightDiscriminantBound
public import P.AbelianHeights.T.TriangularDecompositionOfIdeals
public import P.AbelianHeights.W.WittEliminationForFixedRealizations
public import P.AbelianHeights.U.UniformDegreeBoundForThetaConeLifts
public import P.AbelianHeights.S.ScaledChartAssemblyBounds
public import P.AbelianHeights.S.ScaledChartSpecializationIdentities
public import P.AbelianHeights.E.EffectiveIdealMembershipModP
public import P.AbelianHeights.U.UniformSaturationExponentForPrimes
public import P.AbelianHeights.T.ThetaHeightBoundAssemblyPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem charp_division_bound : UniformChartIdealMembership :=
  uniform_vanishing_of_inputs mem_saturation_of_vanishing uniform_saturation_exponent
    effective_ideal_membership

theorem witt_division_bound : UniformWittChartIdealMembership :=
  witt_elimination_main charp_division_bound

theorem fixed_realization_of_selection (hC : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound) : WittChartCoordinateHeightBound :=
  witt_certificates_imply_height_bound hC witt_division_bound fixed_realization_witt_elimination

theorem witt_norm_product : splittingRootsExist := atlas_splitting_of_root_hypothesis witt_norm_eq_prod_eval_roots

theorem witt_lift_exists : normLiftExists := chart_root_products_of_residue_invariance chart_root_value_eq_of_coeff_zero_eq

theorem witt_lift_compatible : liftsAgreeOnStage :=
  frobenius_relation_exists chart_root_value_eq_of_coeff_zero_eq witt_norm_product

theorem archimedean_height_input : stageHeightBound :=
  assembly_from_scaled_chart_bounds normalized_cone_eval_height_le
    (archimedean_chart_from_estimates exists_separated_primitive_integer balanced_scaling_uniform_constant
      exists_power_bezout_height_bound weighted_integrality_bound discriminant_growth_bound)
    (archimedean_encoding_from_coordinates power_basis_coefficient_bounds normalized_coordinate_height_bound)
    (exceptional_primes_from_heights normalized_coordinate_height_bound)
    (cone_estimate_of_height_bounds exists_small_generator_bounded_index exists_degree_uniform_scaling_bound
      bounded_bezout_power weighted_integrality_bound discriminant_growth_bound)
    (local_encoding_from_coordinates power_basis_coefficient_bounds normalized_coordinate_height_bound)
    (transition_encoding_of_height_bounds normalized_coordinate_height_bound) ratio_bezout_encoding_exists
    (norm_ratio_bound_from_heights normalized_coordinate_height_bound) normRatio_numerator_part_lower_bound integral_specialization_assembly

theorem height_upper_assembly (hC : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound) : ConeHeightBoundWithDiscriminant :=
  cone_height_discriminant_bound (fixed_realization_of_selection hC) has_triangular_decomposition witt_norm_product
    witt_lift_exists witt_lift_compatible eventual_atlas_eval_ne_zero
    witt_lift_satisfies_cone archimedean_height_input cone_height_bound
    normalized_cone_eval_height_le

theorem eventual_frame_height_upper (hC : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound) (hθ : thetaConeExistenceStatement) :
    eventualFrameHeightUpperBound :=
  theta_height_bound_assembly hθ (height_upper_assembly hC) exists_uniform_theta_lift_degree_bound
    relative_log_height_projective

end ArithmeticCore.AbelianHeights2
