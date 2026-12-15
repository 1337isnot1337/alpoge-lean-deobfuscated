/- Reading edition
Assembles the many component implications from the top hypothesis bundle into the height
estimates input structure.
-/

import P.Varieties.D.DirectionConstructionPackage
import P.Varieties.S.SmoothDomainsIntegrallyClosed
import P.Varieties.D.DivisorialLogDeterminantSeparation
import P.Varieties.S.SmoothAffineChartsOfHomogeneousSystems
import P.Varieties.S.SmoothChartsGiveEquations
import P.Varieties.I.InjectiveSpecializationLemma
import P.Varieties.T.TensorChartChangeLaw
import P.Varieties.R.ResidueLocalFrameConstruction
import P.Varieties.L.LogChartPatchExistence
import P.Varieties.P.PolynomialDirectionalDerivativeLogCharts
import P.Varieties.T.TripleFormNonvanishingTransfer
import P.Varieties.S.SpherePointwiseBoundAssembly
import P.Varieties.K.KernelLocalDataFromDirections
import P.AdditionalResults.A.AnalyticJacobianMultiplicityBound
import P.AdditionalResults.J.JacobianPreimageOfHypersurfaceIsNull
import P.Varieties.F.FiniteFiberJacobianTransfer
import P.Varieties.J.JacobianIntegralBoundAssembly
import P.Varieties.M.ModelIntegralBoundAssembly
import P.Varieties.D.DefectIdealIrreducibility
import P.Varieties.R.ReductionFrameConsequence
import P.Varieties.I.IntegralInputFromDirections
import P.Varieties.P.PointFrameIntegralityProof
import P.AdditionalResults.P.ProjectiveFinitenessFromDirections
import P.AdditionalResults.I.IntegralityOfDerivationsUnderFiniteClosure
import P.AdditionalResults.H.HolomorphyAtIdentityFromIntegrality
import P.Varieties.I.IntegralityFromChartLaws
import P.Varieties.R.ReindexingAndGenericPointBounds
import P.Varieties.C.CanonicalSectionTransferBetweenPoints
import P.Varieties.S.ShiftInvarianceFromUniformInputs
import P.Varieties.F.FrameTransportUnderExtension
import P.AdditionalResults.B.BaseChangeSolvabilityFromRigidity
import P.Varieties.A.AlgebraicHeightDominationAssembly
import P.Varieties.A.AlgebraicNumberSpecializationHeights
import P.Varieties.B.BoundedImplicitDerivativeProof
import P.Varieties.F.FieldTowerFinitenessLemmas
import P.AdditionalResults.E.ExistenceOfFieldChartRealizations
import P.Varieties.E.EtaleLocalizationCharts
import P.Varieties.C.ChartNonvanishingDensityProof
import P.Varieties.B.BaseChangeCompatibilities
import P.Varieties.E.EliminationWeightedIterateBound
import P.Varieties.L.LogChartDirectionalBounds
import P.Varieties.F.FullPairWitnessOnBalls
import P.Varieties.S.SubstitutionStepAssembly
import P.AdditionalResults.L.LocalConstancyImpliesGlobalConstancy
import P.Varieties.P.ProjectiveLineIndexAssembly
import P.Varieties.U.UnitGramWeightedCondition
import P.Varieties.I.IterateBoundFromDirectionalBound
import P.AdditionalResults.A.AveragedDiskIntegralBound
import P.Varieties.I.IteratedMapBaseChange
import P.Varieties.C.CoefficientDescentToSubalgebras
import P.Varieties.C.ComplexIntegralTensorExistence
import P.Varieties.C.ComplexDifferentialFieldExtension
import P.Varieties.A.AlgClosedIntegralTensorExistence
import P.Varieties.T.TensorInLogAndCoefficientFrames
import P.Varieties.D.DifferentialFramesOverAlgebraicClosure
import P.Varieties.L.LogarithmicTensorDescent
import P.Varieties.L.LogTensorFramesOverClosures
import P.Varieties.P.ProjectiveIdealLogTensorExistence
import P.Varieties.N.NonarchimedeanBoundsForDerivationFrames
import P.Varieties.B.BoundedGeneratingCoordinatesFromDirections
import P.Varieties.B.BoundedModelFromGoodReduction
import P.Varieties.V.ValuativeControlledApproximation
import P.Varieties.C.ControlledMoveIntegrality
import P.Varieties.C.ControlledApproxDenominatorProof
import P.Varieties.C.CharZeroFourPolynomialDegreeBound
import P.Varieties.S.SmallIdealGeneratorsAndResidues
import P.Varieties.C.ConjugatorDenominatorClearing
import P.Varieties.B.BoundedConjugateCoefficients
import P.Varieties.S.SeparableSpecializationAssembly
import P.Varieties.S.SizeBoundsAndIntegralCoefficients

namespace ProjectiveVarieties2

theorem height_estimates_input : FoundationalImplications where
  rings := construction_of_directions
  baseData4 := smooth_domain_integrally_closed
  mem_range_of_mem_all_dvr := integral_of_mem_all_dvr
  directionsData := affine_chart_smooth
  localData4 := smooth_charts_give_equations
  eq_zero_of_bounded_coefficients := vanishes_of_mem_saturation_map
  directionsBound := tensor_chart_change_law
  patchData := local_frame_of_residue
  patches := log_chart_patch_of_smooth_charts
  directionData := model_is_log_chart
  directionBounds := model_triple_form_nonvanishing
  directionCompatibility := sphere_pointwise_bound_holds
  slot_optional_label_card_le := valuation_containment_bound
  tsum_lintegral_jacobian_sq_le_mul_volume := jacobian_integral_le_of_directions
  null := jacobian_preimage_null
  kernelData := finite_fiber_jacobian_transfer_of_kernel
  jacobianData := jacobian_integral_bound_of_transfer
  jacobianCompatibility := model_integral_bound_of_inputs
  irred := irred_of_directions_and_aux
  uniformBound4 := reduction_frame_consequence
  irredInput := integral_input_of_directions
  patchCompatibility := point_frame_integrality_proof
  patchAux := finiteness_of_directions_included
  holomorphicInput := derivation_integral_of_finite_closure
  holomorphic := holomorphic_at_identity_of_integrality
  integral := integral_of_chart_laws
  integralCompatibility := bound_of_directions_and_integrality
  derivation_eq_zero_of_coeff := comparison_of_directions_and_frame_bounds
  boundInputs := shift_invariant_of_inputs
  shiftData3 := frame_transport_under_extension
  heightBound20 := descent_of_rigidity_and_base_change
  heightDomination := algebraic_height_domination_holds
  product := tagged_index_bound_exists
  root := local_extension_bound2
  hRelation39 := point_bound_assembly
  comparisonData2 := exists_field_chart_realization
  directionsCover := consequence_of_directions_included
  directionInput := chart_nonvanishing_density_holds
  period_representation_bounds := holomorphic_family_proof
  comparison3 := elimination_weighted_iterate_bound_proof
  connectionData := log_chart_directional_bound
  connected := full_pair_witness_ball
  bounded := bounded_of_chart_inputs
  locally_constant_of_closed_fibers := locally_constant_is_constant
  line := projective_line_index_of_charts
  indexData := unit_gram_weighted_of_analytic_family
  mainInput := iterate_bound_of_directional_bound
  directionsFrames := disk_integral_bound_of_estimates
  projectiveInput := iterated_map_base_change_of_inputs
  boundedConstruction := bounded_iterated_model_of_components
  projectiveConstruction := complex_integral_tensor_of_inputs
  complexifyPolynomial := complex_embedding_consequence
  shiftInput := alg_closed_integral_tensor_exists
  assembly := tensor_in_log_frames_of_inputs
  initialReduction := tensor_differential_frames_proof
  reductionData := log_tensor_descent
  combineReduction := log_tensor_potential_good_reduction_proof
  projective_ideal_log_tensor_existence_holds := log_tensor_of_good_reduction
  directionsPresent := frameBounds_of_directions
  present := height_bounded_specialization_exists
  reductionCompatibility := good_reduction_bounded_model_proof
  sectionData := good_model_controlled_approx
  integrality5 := controlled_move_integrality
  defectInput := controlled_approx_denominator_bound_proof
  reduction10 := char_zero_four_degree_bound
  auxiliaryData2 := small_ideal_generators_residues
  deriveAuxiliary := conjugator_denominator_clearing
  reductionInput := bounded_conjugate_coefficients
  reduce := separable_specialization_of_bounds
  positivity2 := integral_coefficient_bound

end ProjectiveVarieties2
