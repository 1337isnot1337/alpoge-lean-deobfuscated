/- Reading edition
Assembles the auxiliary parameter estimates from named ingredient lemmas and combines them
with curve geometry and height base change inputs to obtain the explicit bounds and two
variety results.
-/

import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.Curves.A.AffineCurveRingsAsDedekindDomains
import P.Curves.F.FiniteAtlasForNodalFamilies
import P.Curves.F.FactorialScaleProperCover
import P.Curves.B.BoundedSumsAndPointwiseEvaluation
import P.Curves.C.CanonicalSemiampleUnits
import P.Curves.S.SectionHeightFromLocalEstimates
import P.Curves.P.PlanePresentationsUnderBaseChange
import P.Curves.D.DerivationVanishingFromCramerIdentity
import P.Curves.S.SmoothLocusOnNodalFamilyCharts
import P.Curves.C.CommonDenominatorsFromFieldClosure
import P.Curves.F.FrameHeightsFromLocalInequalities
import P.Curves.T.TranscendenceBasisTranslationEmbeddings
import P.Curves.J.JacobianCramerDerivationIdentity
import P.Curves.F.FractionFieldDerivationsAndLocalForms
import P.Curves.Q.QuasiFiniteDegreeBound
import P.Curves.T.TruncatedInverseSquareEstimate
import P.Curves.J.JacobianDerivationAppendStability
import P.Curves.Q.QuadraticEllipseConjugateStep
import P.Curves.U.UniformSectionDataAssembly
import P.Curves.S.SmoothCurveFamilyRealization
import P.Curves.S.SmoothFiberExistenceStep
import P.Curves.P.PointwiseBoundedDifferentialRepresentation
import P.Curves.A.AffineFiberEvaluation
import P.Curves.F.FiberSpecializationValues
import P.Curves.N.NodalFamilyHeightEstimateAssembly
import P.Curves.A.AffineBasePointsAndFiberFiniteness
import P.Curves.S.ScaledFiltrationsFromPlaces
import P.Curves.R.RestrictedPolynomialUnits
import P.Curves.P.ProjectiveEvaluationStep
import P.Curves.J.JacobianDerivationFromCofactors
import P.Curves.E.ExplicitBoundedSetArithmetic
import P.Curves.U.UltraproductFieldDegreeStep
import P.Curves.B.BoundedMonomialsInUltraproducts
import P.Curves.U.UltraproductMaximalIdeal
import P.Curves.C.ConjugateTransferAlgebraic
import P.Curves.U.UltrafilterPointValuation
import P.Curves.F.FiniteBivariateExponentSets
import P.Curves.U.UltraproductRationalFunctionFields
import P.Curves.U.UltraproductBoundedSubring
import P.Curves.L.LocalPrincipalIrreducibilityInput
import P.Curves.D.DifferentialGrowthUnderAlgebraGeneration
import P.Curves.S.ScalingPowersOfKaehlerDifferentials
import P.Curves.B.BoxCombinationBound
import P.Curves.S.SpecializationHeightByContradiction
import P.Curves.J.JacobianPreservationUnderAddedGenerator
import P.Curves.N.NodeAndCuspJacobianExamples
import P.Curves.D.DualNumberDerivationSmoothFiber
import P.Curves.L.LaurentParameterDifferential
import P.Curves.U.UniformScaleBoundsOnNodalCharts
import P.Curves.J.JacobianDeterminantPermutation
import P.Curves.T.TwoGeneratorExtensionDegreeBounds
import P.Curves.R.RescalingPowerQuotients
import P.Curves.I.ImageScalingStep
import P.Curves.C.CurveConstantsAndGenericGerms
import P.Curves.F.FiberCoverPullbackSections
import P.Curves.T.TangentVectorsAndPresentationDerivations
import P.Curves.B.BivariateRelationsFromFieldDegrees
import P.Curves.U.UltraproductDegreeInvariance
import P.Curves.U.UniformizerRestrictionFacts
import P.Curves.D.DirectionalRigidityFromFiniteFibers
import P.Curves.R.RootHeightCoefficientBound
import P.Curves.I.IntegerPolynomialHeightBounds
import P.Curves.J.JacobianChangeOfRelations
import P.Curves.C.ConstantRescalingOfSections
import P.Curves.S.SectionValueAtFieldPoints
import P.Curves.F.FiniteGeneratorsForNodalDerivativeIdeals
import P.Curves.A.AlmostSuperadditiveUnits
import P.Curves.S.SmoothCurveChartJacobianMinor
import P.Curves.G.GeometricIntegralityFromStalkDomains
import P.Curves.S.SmoothRestrictionCharts
import P.Curves.C.CoefficientSizeTransferAtValuations
import P.Curves.D.DerivationsAndJacobianCofactors
import P.Curves.R.RankOneTangentProportionality
import P.Curves.R.RegularAndUnitLociOfRationalFunctions
import P.Curves.S.StalkResiduesAndPointValues
import P.Curves.C.ComplexFiberIntegralBoxEstimates
import P.Curves.F.FamilyHeightFromSectionBounds
import P.Curves.A.AssemblyOfCurveHeightProperties

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  base_change2 := exists_jacobian_derivation
  reduction_good := dualising_derivation_uniqueness
  kernel_finite := jacobian_presentation_snoc
  torsion_injective := derivation_kernel_step
  tangent_space := jacobian_derivation_step
  formal_group := dualising_derivation_identity
  torsion_bound := tangent_derivation_of_jacobian_zero
  tangent_torsion := derivation_dependence_of_local_freeness
  height_lower := jacobian_criterion_of_derivation
  height_upper := plane_curve_chart
  canonical_height := nodal_derivative_ideal_generators
  descent_map := node_and_cusp_derivations
  selmer_bound := determinant_bound_step
  rank_bound := cramer_quotient_chain
  lattice_covolume := standard_smooth_local_domain
  lattice_minimum := ultraproduct_field_step
  gap_principle := polynomial_result_of_finite_exponents
  repulsion := ultraproduct_field_generation
  large_points_gap := ultraproduct_transcendence
  small_points := ultraproduct_degree_step
  counting_large := ultraproduct_field_degree_step
  counting_small := two_generator_transcendence
  sphere_packing := pair_relations_of_field_structure
  cone_bound := conjugate_transfer_step
  angle_bound := transcendental_translation_embeddings
  total_count := exists_embedding_of_transcendental
  final_bound := square_zero_basis_change_rigidity
  clearS := polynomial_relation_of_algebraic
  coeff_height_bound := integral_specialization_step
  root_height_le_log := specialized_root_height_bound2
  discriminant_bound := specialization_height_bound4
  resultant_bound := section_height_input_step
  norm_bound := ultraproduct_bound_step
  liouville_bound := bounded_set_arithmetic
  siegel_lemma := box_estimate3
  aux_polynomial := estimate_of_inv_max_sq_bound
  vanishing_order := box_combination_step
  zero_estimate := differential_power_estimate
  extrapolation2 := number_field_height_estimate
  interpolation2 := local_ring_properties
  box_estimate2 := section_space_step
  point_evaluation_fiber := point_evaluation_of_local_ring_properties
  fiber_count := projective_evaluation_step
  specialization3 := ultrafilter_point_step
  transformed_size := valuation_specialization_of_proper
  size_monotone := proper_cover_bound_step
  cube_input := fiber_cover_input_step
  grid_bound := bounded_sum_product_evaluation
  column_bound := generic_field_point_properties
  gram_det := curve_local_facts_of_germ_properties
  nondegenerate_pair := affine_curve_ring_properties
  isometry_mod_four := parameter_differential_step
  lp_isometry := geometric_integrality
  hermitian_pairing := plane_presentation_base_change
  theta_transport := infinite_depth_scaling_step
  unipotent_preserves := section_height_bound
  coset_reduction := canonical_semiample_step
  frame_solution := exists_local_differential_generators2
  valuation_ring := almost_superadditive_step
  open_chart := nodal_chart_smooth_locus
  noetherian2 := exists_finite_nodal_chart_cover
  sign_condition := affine_fiber_evaluation_step
  weight_simplex := smooth_fiber_membership_step
  cut_weight := pointwise_bounded_representation
  block_compat := fiber_differential_growth
  exceptional_bound := fiber_specialization_step
  graded_family := smooth_restriction_step
  trailing_coeff := smooth_fiber_existence_step
  descent_step := nodal_height_bound_of_step_estimates
  descent_base := affine_fiber_finiteness
  first_counting_condition2 := affine_open_properties
  second_counting_condition2 := local_bound_of_rescaled_quotients
  counting_total := image_scaling_step
  tail_bound := uniform_chart_scale_bounds
  growth_bound2 := uniform_section_data_step
  closing_bound := family_realization
  main_theorem2 := family_height_bound

theorem effective_height_results : ExplicitBoundsAndTwoVarietyInputs := slope_one_ingredients.top (weighted_copy_family_properties curve_geometry_inputs (all_ingredients.second_effective_companion (SmoothCurveData.curve_construction_steps.before curve_prerequisites_assembly))
  MilnorWood2.ArithmeticModel.height_base_change)

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
