/- Reading edition
Combines Gaussian estimates, theta transformation formulas, and algebraic integrality
criteria to derive weighted relations and conditional bounds on independent polynomial
evaluations.
-/

module
public import P.AbelianHeights.M.MonicRelationsOverIdealPowers
public import P.AbelianHeights.I.IntegralityFromPolynomialBound
public import P.AbelianHeights.I.IntegralCharacterLifting
public import P.AbelianHeights.F.FourierExpansionsOfThetaMonomials
public import P.AbelianHeights.T.ThetaFrameIntegralityAssembly
public import P.AbelianHeights.G.GaussianFourierTransformSiegel
public import P.AbelianHeights.F.FrameRegularityFromThetaWeights
public import P.AbelianHeights.S.SiegelImaginaryDeterminantTransform
public import P.AbelianHeights.L.LiftingApproximationFromDominance
public import P.AbelianHeights.D.DominantMapGenericLifting
public import P.AbelianHeights.C.ContinuousRootQuotient
public import P.AbelianHeights.I.IntegralDependenceFromUnitSpan
public import P.AbelianHeights.N.NonIntegralInverseNonunit
public import P.AbelianHeights.T.ThetaBoundsOnReducedSiegelDomain
public import P.AbelianHeights.F.FrameCongruenceFromThetaConstants
public import P.AbelianHeights.S.SymplecticThetaFrameTransformation
public import P.AbelianHeights.T.ThetaFrameNonzeroMultiplierLaw
public import P.AbelianHeights.G.GaussianLatticeTailBound
public import P.AbelianHeights.T.ThetaPoissonSummation
public import P.AbelianHeights.T.ThetaPolynomialDimensionBound
public import P.AbelianHeights.W.WeightedHomogeneousThetaLift
public import P.AbelianHeights.S.SemidefiniteSymmetricIndexCounting
public import P.AbelianHeights.D.DenseApproximationFromFiberLifting
public import P.AbelianHeights.R.ReducedQuadraticShiftEstimates
public import P.AbelianHeights.A.AlgebraicCoefficientDescent
public import P.AbelianHeights.C.ContinuityOfPolynomialRoots
public import P.AbelianHeights.S.SiegelNonvanishingConnected
public import P.AbelianHeights.S.SiegelFourierCuspDecay
public import P.AbelianHeights.T.ThetaFrameWeightedDimensionBounds
public import P.AbelianHeights.P.PolynomialGaussianTailBounds
public import P.AbelianHeights.W.WeightedPolynomialRealBounds
public import P.AbelianHeights.P.PolynomialLineDifferentiability
public import P.AbelianHeights.S.SiegelIdentityPrinciple
public import P.AbelianHeights.S.SiegelMaximumPrincipleVanishing
public import P.AbelianHeights.W.WeightedModularNormMaximum
public import P.AbelianHeights.I.InductiveVanishingOfThetaForms
public import P.AbelianHeights.I.IntegralSymplecticGroupGenerators
public import P.AbelianHeights.T.ThetaCoordinateModelAssembly
public import P.AbelianHeights.T.ThetaInversionViaGaussianFourier
public import P.AbelianHeights.T.ThetaCharacteristicPeriodicity
public import P.AbelianHeights.T.ThetaIntegralTranslationLaw
public import P.AbelianHeights.T.ThetaCharacteristicUnimodularChange
public import P.AbelianHeights.T.ThetaEvaluationRankByHomogeneousDegree
public import P.AbelianHeights.S.SiegelSpaceThetaTransformations
public import P.AbelianHeights.T.ThetaConstantTransformationsByGenerators
public import P.AbelianHeights.T.ThetaConstantSymplecticTransformation
public import P.AbelianHeights.T.ThetaDerivativeIdentities
public import P.AbelianHeights.W.WeightedThetaSeriesDifferentiability
public import P.AbelianHeights.W.WeightedThetaLocalMajorant
public import P.AbelianHeights.T.ThetaConstantNonvanishingByDuplication
public import P.AbelianHeights.T.TwistedFrameRegularity
public import P.AbelianHeights.W.WeightedHomogeneousThetaScaling
public import P.AbelianHeights.W.WeightedThetaVanishingArgument

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open ThetaCoordinateModel

theorem gaussian_polynomial_tail_bound : PolynomialThetaTailBound :=
  polynomial_tail_bound_assembly reduced_quad_shift_bound gaussian_lattice_tail_bound

theorem shifted_gaussian_polynomial_tail_bound : TwistedThetaTailBound :=
  weighted_polynomial_bound_assembly gaussian_polynomial_tail_bound

theorem exists_approximating_points_off_zero : liftingApproxSequence :=
  lifting_approx_of_dominance_holds dominant_generic_lifting_holds
    (dense_approx_of_fiber_lifting (character_lifting_of_root_continuity roots_continuous_holds))

theorem integral_of_polynomial_growth : polyBoundImpliesIntegral :=
  integrality_of_poly_bound_holds exists_approximating_points_off_zero nonintegral_inverse_nonunit

theorem monic_relation_of_linear_growth : linearBoundImpliesIdealIntegral :=
  monic_relation_assembly exists_approximating_points_off_zero integral_dependence_of_unit_span

theorem theta_series_regular_and_deriv : weightedThetaDifferentiability :=
  weighted_series_differentiable weighted_theta_local_majorant

theorem theta_values_as_polynomial_series : thetaWeightedSeriesIdentities :=
  theta_identities_of_differentiability theta_series_regular_and_deriv

theorem theta_and_frame_continuity : thetaAndFrameLineRegularity :=
  frame_regularity_weighted_theta theta_series_regular_and_deriv theta_values_as_polynomial_series
    polynomial_line_regularity

theorem continuous_quotient_of_monic_relation : integralQuotientContinuousExtension :=
  continuous_root_quotient_assembly polynomial_line_regularity siegel_identity_principle
    siegel_nonvanishing_set_preconnected

theorem theta_inversion_formula : thetaInversionFormula :=
  theta_inversion_of_poisson gaussian_fourier_transform_siegel theta_poisson_summation

theorem theta_transform_of_symplectic_action (hA : symplecticActionWellDefined2) : thetaConstantTransformation :=
  theta_transform_of_generator_formulas theta_inversion_formula theta_integral_translation
    theta_unimodular_invariance theta_characteristic_identities integral_symplectic_generators hA

theorem frame_transform_of_symplectic_action (hA : symplecticActionWellDefined2) :
    thetaTransformationLaw :=
  theta_transformation_reduction theta_inversion_formula theta_integral_translation
    theta_unimodular_invariance theta_characteristic_identities integral_symplectic_generators hA

theorem theta_transform_of_series_formulas (hA : symplecticActionWellDefined2) : thetaFrameTransformation :=
  frame_transformation_from_constants (theta_transform_of_symplectic_action hA) theta_series_regular_and_deriv
    theta_values_as_polynomial_series hA thetaConstant_nonvanishing

theorem frame_transform_of_series_formulas (hA : symplecticActionWellDefined2) : thetaFrameTransformationLaw :=
  frame_transform_of_nonzero_factors (frame_transform_of_symplectic_action hA) theta_series_regular_and_deriv
    theta_values_as_polynomial_series hA thetaConstant_nonvanishing

theorem weighted_components_vanish : weightedComponentsVanish :=
  weighted_theta_vanishing_holds (frame_congruence_from_constants_proof
    (theta_symplectic_transformations theta_inversion_formula theta_integral_translation
      theta_characteristic_identities)
    theta_series_regular_and_deriv theta_values_as_polynomial_series thetaConstant_nonvanishing)

theorem reduced_theta_estimate (hA : symplecticActionWellDefined2) (hR : siegelReductionExists) :
    frameThetaConstantBound :=
  thetaConst_bounds_on_reduced (theta_transform_of_series_formulas hA) hA hR gaussian_polynomial_tail_bound
    theta_values_as_polynomial_series

theorem reduced_frame_estimate (hA : symplecticActionWellDefined2) (hR : siegelReductionExists) :
    weightedVanishingFromFourier :=
  conjugate_vanishing_all_genus (theta_polynomial_transformation (frame_transform_of_series_formulas hA))
    (twisted_frame_assembly theta_and_frame_continuity polynomial_line_regularity) hA
    imDet_transformation_law hR weighted_norm_max_attained modular_form_vanishes_at_max_point
    (weighted_theta_cusp_decay weighted_theta_local_majorant theta_values_as_polynomial_series
      gaussian_polynomial_tail_bound)

theorem weighted_card_bound_of_reduction (hA : symplecticActionWellDefined2) (hR : siegelReductionExists) :
    WeightedDimensionBound :=
  theta_frame_dimension_bound_assembly fourier_coefficient_map_exists semidefinite_index_count_bound
    (reduced_frame_estimate hA hR)

theorem step_aux_of_reduction (hA : symplecticActionWellDefined2) (hR : siegelReductionExists) :
    thetaAlgebraicDependence :=
  scaled_theta_bound_of_graded_bounds (theta_space_dimension_bound fourier_coefficient_map_exists
    semidefinite_index_count_bound (weighted_theta_relation_lift (reduced_frame_estimate hA hR)))

theorem theta_integrality_of_reduction (hA : symplecticActionWellDefined2) (hR : siegelReductionExists)
    (hI : GenericPointsAreThetaValues) : ThetaCoordinateModel.FrameIntegralOverThetaConstants :=
  frame_integrality_assembly (reduced_theta_estimate hA hR) hI integral_of_polynomial_growth
    weighted_components_vanish (algebraic_relations_descend fourier_coefficient_map_exists) siegel_identity_principle
    theta_and_frame_continuity polynomial_line_regularity

theorem theta_consequence_of_integrality (hA : symplecticActionWellDefined2) (hR : siegelReductionExists)
    (hI : GenericPointsAreThetaValues) : ThetaModelHoldsAtLargeLevel :=
  theta_model_assembly (theta_integrality_of_reduction hA hR hI) weighted_components_vanish
    siegel_identity_principle theta_and_frame_continuity polynomial_line_regularity
    continuous_quotient_of_monic_relation

end ArithmeticCore.AbelianHeights2
