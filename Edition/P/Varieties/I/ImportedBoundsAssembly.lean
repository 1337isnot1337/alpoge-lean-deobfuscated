/- Reading edition
Assembles imported iterated bounds and primary matrix facts into the final combined
theorem package via a single composition step.
-/

import P.Varieties.H.HolomorphicImpliesSmooth
import P.Varieties.S.SpectralProjectorFactsProof
import P.Varieties.S.Sl2LowWeightVanishing
import P.Varieties.F.FiltrationProjectorDerivative
import P.Varieties.P.ProjectorHolomorphicFrameProof
import P.Varieties.S.Sl2FiltrationProjectorDerivation
import P.Varieties.H.HiggsFieldCommutation
import P.Varieties.C.CanonicalFormMatrixConjugation
import P.Varieties.N.NilpotentCommutatorBoundProof
import P.Varieties.N.NearUnitaryMatrixContinuity
import P.Varieties.G.GramDeterminantPluriLowerBound
import P.Varieties.G.GramCurvatureBoundAssembly
import P.Varieties.H.HiggsSchwarzBoundAssembly
import P.Varieties.K.KaehlerIdentitiesFromSl2Actions
import P.Varieties.W.WeakStrongClosureAgreement
import P.Varieties.B.BoundedCommutatorOperatorClasses
import P.Varieties.H.HarmonicSpaceFiniteDimensional
import P.Varieties.G.GraphClosureSolvability
import P.Varieties.H.HarmonicMatrixRepresentation
import P.Varieties.H.HarmonicBasisTransport
import P.Varieties.F.FrameHeightBoundsViaSpecialization
import P.Varieties.T.TransportedBasisContinuity
import P.Varieties.B.BoundaryPeriodsFromLoopEstimates
import P.Varieties.C.ComplexLinearRealMatrixFacts
import P.Varieties.F.FormModelsFromFrameReductions
import P.Varieties.E.ExteriorProductFrameIdentities
import P.Varieties.F.FermionicFockOperatorModel
import P.Varieties.C.CliffordPairingSlTwoTriple
import P.Varieties.H.HodgeSignOperatorPositivity
import P.Varieties.B.BeltramiOperatorNormEstimate
import P.Varieties.A.AnticommutingOperatorSpectralFacts
import P.Varieties.W.WirtingerDiracOperatorCalculus
import P.Varieties.D.DiffeomorphismNaturalityProof
import P.Varieties.D.DolbeaultIntegrationByParts
import P.Varieties.C.ConvolutionDerivativeEstimates
import P.Varieties.M.MollifierHomotopyFactsProof
import P.Varieties.M.MollifierDerivativeEstimates
import P.Varieties.H.HodgeDecompositionAssembly
import P.Varieties.C.ChartOperatorIdentitiesAssembly
import P.Varieties.H.HolomorphicParameterDerivative
import P.Varieties.C.ChartLocalizationProperties
import P.Varieties.L.LocalDiracOperatorChartLemmas
import P.Varieties.S.SmoothMetricOperatorDependence
import P.Varieties.C.CompatiblePermutationLiftsAssembly
import P.Varieties.V.VolumeMeasureExistence
import P.Varieties.S.SmoothBumpAndPartitionOfUnity
import P.Varieties.P.PairingContinuityAndBounds
import P.Varieties.S.StandardPencilLinearity
import P.Varieties.P.PointwiseNormEstimates
import P.Varieties.O.OperatorModelCompatibilityAssembly
import P.Varieties.D.DifferentialOperatorSkewAdjointness
import P.Varieties.S.SkewAdjointModelAxioms
import P.Varieties.P.PullbackPreservesCharts
import P.Varieties.C.CompactlySupportedL2Bounds
import P.Varieties.C.ChartLocalizedSmoothingSymmetry
import P.Varieties.S.SmoothingCommutesWithDifferential
import P.Varieties.S.SmoothingCommutesWithAlgebra
import P.Varieties.S.SmoothingHomotopyAssembly
import P.Varieties.S.SmoothingOperatorNearCompactness
import P.Varieties.T.TopFormSectionProperties
import P.Varieties.D.DeformationOperatorProperties
import P.Varieties.M.ModelPullbackAlongHomeomorphism
import P.Varieties.P.PullbackModelUniqueness
import P.Varieties.D.DiracOperatorGaugeTransformation
import P.Varieties.H.HalfSupportIntegralBound
import P.Varieties.T.TransportedSigmaContinuity
import P.Varieties.F.FamilyConjugationFormula
import P.Varieties.T.TransportedTopFormHolomorphy
import P.Varieties.S.SectionRegularityApproximation
import P.Varieties.C.CompletionHodgeRegularity
import P.Varieties.D.DbarExactLinearityAndBounds
import P.Varieties.T.TorsionOperatorTransportUniqueness
import P.Varieties.H.HolomorphicVariationOfFamilies
import P.Varieties.K.KernelImpliesGloballyExact
import P.Hypersurfaces.F.FrobeniusNormOfComplexMatrices
import P.Hypersurfaces.G.GramDeterminantEstimateCollection
import P.Hypersurfaces.M.MatrixConjugationCommutatorEstimate
import P.Hypersurfaces.C.CommutatorWeightedDeterminantBound
import P.Hypersurfaces.A.AnalyticSupportFromDeterminantErrors
import P.Hypersurfaces.L.LogarithmicDiskBarrier
import P.Hypersurfaces.D.DiskBoundFromAnalyticSupports

namespace ProjectiveVarieties2.OperatorModel

theorem allFoundationalLaws : FoundationalLaws where
  hEstimate14 := holomorphicContDiff
  A1 := spectralProjectorFacts
  A2 := sl2LowWeightVanishing
  hHost := filtration_projector_deriv_of_spectral
  form_line_reduction := projectorHolomorphicFrame
  LinearSubst := adaptedFrameExistence_of_laws
  JacobianTransfer := derived_of_frame_laws
  CanonicalFormConstruction := hodge_bundle_structure
  C0 := arithmetic_computability
  C1 := word_polynomial_bounds
  approxLift := gram_det_pluri_lower_bound
  fieldEmbedding := gram_det_curvature_bound
  matrixBound2 := higgsSchwarzBound_of_laws
  kaehlerIds := kaehler_identities_of_sl2_facts
  harmonicBase := weak_eq_strong_closure
  harmonicChar := commutator_bounds_assembly
  harmonicFiniteDim := harmonic_finite_dim_of_kaehler
  orthogonalSolvability := graph_closure_solvability
  filtrationModule := harmonic_matrix_rep_of_spectral_facts
  FrameHeight := coordinateTransport_of_hypotheses
  frameHeightBounds := frame_height_bounds_holds
  transported_basis_of_kaehler := transported_basis_continuous_of_identities
  AdjointOps := boundary_periods_from_loop_bounds2
  hGNonneg8 := complex_linear_facts_assembly
  hOneLe11 := form_models_exist_proof
  G2 := structure_of_linear_algebra_facts
  contractionIds := fock_model_of_pullback_facts
  lefschetzTriple := lefschetz_triple_assembly
  hodgeSign := hodge_sign_positivity_of_inputs
  Inputs4 := beltrami_operator_norm_bound
  ComplexStructure2 := complex_embedding_facts_of_axioms
  delBarIds := del_bar_identities_of_contractions
  E2 := diffeoNaturality_of_laws
  levelEstimates := integration_by_parts
  operatorBound := convolutionEstimates
  integralEstimate := mollifierHomotopyFacts_of_laws
  E6 := friedrichsCommutatorBound_of_laws
  E7 := holomorphicL2Limit_of_laws
  E8 := chart_operator_identities_of_inputs
  auxIdentity := holomorphic_parameter_derivative
  D1 := holomorphicChartLaws_of_laws
  D2 := bundleChartLaws_of_laws
  auxInput10 := endomorphism_field_representation_of_charts
  HolomorphicChartDerivatives := compatible_lifts_of_chart_inputs
  heightTransfer := volume_measure_exists_of_inputs
  SmoothBump := partitionOfUnity_of_laws
  CompactUniformBounds := pairing_bounds_of_inputs
  StandardPencilLemmas := gaussian_filtration_model_exists
  PointwiseNormEstimates := pointwise_norm_properties_holds
  PointwiseActionOperators := operator_model_compatible_of_inputs
  DifferentialSkewAdjointProof := differential_skew_adjoint_holds
  OperatorRealizationLemmas := model_satisfies_axioms_of_skew_adjoint
  seriesInput := pullback_preserves_charts_proof
  hJNonneg7 := compact_support_l2_assembly
  formFiberModel := smoothing_operator_symmetric_assembly
  smoothingBound := smoothing_commutes_with_d
  smoothingCommutes := smoothing_commutes_with_algebra_proof
  smoothingHomotopy := smoothing_homotopy_of_inputs
  nearlyCompact := smoothing_nearly_compact_holds
  HolomorphicFrameSmoothness := top_form_section_properties_hold
  K1 := deformationOperatorProperties_of_laws
  harmonicTransfer := modelPullback_of_hypotheses
  EstimateFacts := pullback_iso_of_hypotheses
  OperatorBounds := dirac_gauge_transform_of_inputs
  classBound := family_deformation_properties
  finiteClasses := transported_sigma_continuous
  secondCompanion2 := transported_number_operator_expansion
  OperatorExpansion := transported_top_forms_holomorphic
  T1 := derived_of_extended_laws
  hMulLe17 := harmonic_regularity_lift
  FormFiber := deformation_map_linear_bound_of_inputs
  FrameModel := operator_transport_of_homeomorphism
  HolomorphicFrameData := family_varies_holomorphically_of_inputs
  boundedForms := kernel_implies_globally_exact

theorem to_combined_input : DirectionsIncluded :=
  ⟨SmoothHypersurfaces2.OperatorModel.matrix_frobenius_facts, SmoothHypersurfaces2.OperatorModel.gram_determinant_properties, SmoothHypersurfaces2.OperatorModel.weighted_pairing_det_bound SmoothHypersurfaces2.OperatorModel.matrix_frobenius_facts SmoothHypersurfaces2.OperatorModel.gram_determinant_properties (SmoothHypersurfaces2.OperatorModel.conjugation_bound_of_matrix_norms SmoothHypersurfaces2.OperatorModel.matrix_frobenius_facts), SmoothHypersurfaces2.OperatorModel.analytic_determinant_support,
    SmoothHypersurfaces2.OperatorModel.schwarz_disk_bound_of_support_rules SmoothHypersurfaces2.OperatorModel.log_support_rules⟩

theorem outputMatrix : CurvatureLaws := allFoundationalLaws.outputMatrix to_combined_input

end ProjectiveVarieties2.OperatorModel
