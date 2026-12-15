/- Reading edition
Packages the reduction lemmas, projective geometry inputs and operator model laws, then
combines them to show that the lattice theta bound holds for every admissible family of
forms.
-/

import P.Varieties.O.OperatorModelChainInstance
import P.Varieties.P.PointwiseTransportFacts
import P.Varieties.H.HolomorphicPullbackChartLemmas
import P.Varieties.P.PullbackSectionRepresentation
import P.Varieties.C.CliffordWordQuadraticGrowth
import P.Varieties.H.HomeomorphicVolumeEquality
import P.Varieties.P.ProductManifoldBlockCharts
import P.Varieties.P.ProductChartPropertiesProof
import P.Varieties.C.CanonicalFormChartDescent
import P.Varieties.J.JacobianPullbackWirtingerFormulas
import P.Varieties.P.PulledBackMetricKahlerPotential
import P.Varieties.V.VolumeComparisonViaFrames
import P.Varieties.B.BoundedFormsAssembly
import P.Varieties.P.ProductPullbackOperatorBound
import P.Varieties.K.KahlerPotentialLinearCombinations
import P.Varieties.P.PullbackMetricConstruction
import P.Varieties.P.PullbackMetricCohomology
import P.Varieties.F.FamilyOperatorWeightAssembly
import P.Varieties.L.LogNormCurvatureEstimate
import P.Varieties.P.PerturbedDeterminantContinuity
import P.Varieties.A.AnalyticReparametrizationOfImmersions
import P.Varieties.S.SquareNormCoverBound
import P.Varieties.L.LowGenusDiagonalCurveReduction
import P.Varieties.C.ConeTangentSpaceCriterion
import P.Varieties.G.GramDeterminantProductBound
import P.Varieties.F.FamilyEndomorphismFieldExists

namespace ProjectiveVarieties2.OperatorModel

theorem pullback_bound_reductions_hold : PullbackBoundReductions := ⟨pointwise_transport_of_inputs, pullback_form_properties_holds, pullback_section_representation_holds, clifford_word_bound_assembly, homeomorphic_volume_eq_of_inputs⟩

theorem projective_geometry_reductions_hold : ProjectiveGeometryReductions where
  primeSelection2 := product_manifold_exists
  productCharts := product_chart_properties
  diagonalRestriction2 := chartDensity_of_laws
  AuxiliaryResults14 := potentialPullbackCompatible_of_laws
  PulledBackMetricPerturbation := perturbedPullbackMetricFacts_of_laws
  Specialization9 := metric_change_volume_comparison
  measureBound2 := pullbackOperatorBound_of_laws
  etaPoly := multi_pullback_power_bound_of_inputs
  MetricLinearCombinations := metric_change_assembly
  PullbackMetricConstruction := pullback_metric_exists_of_inputs
  PullbackMetricCohomology := pullback_metrics_cohomologous_of_inputs
  boundedGensData := family_operator_weight_of_inputs
  Scale2 := log_norm_curvature_bound_holds
  PerturbedDeterminantContinuity := perturbed_determinant_continuous
  AnalyticLiftCriterion := analytic_lift_criterion_holds
  CanonicalVolumeDensity := square_norm_integral_cover_bound
  LowGenusReduction := low_genus_reduction_of_graph_param
  ConeTangentCriterion := cone_tangent_criterion_holds
  FrameDeterminantBounds2 := gram_det_bound_of_properties
  instMap := family_endomorphism_field_exists_proof

theorem to_core_analytic_inputs : CoreAnalyticInputs := operator_model_laws.to_core_analytic_inputs outputMatrix

theorem projective_geometry_inputs_hold : ProjectiveGeometryInputs := projective_geometry_reductions_hold.outputMatrix to_core_analytic_inputs (pullback_form_properties_holds outputMatrix.toExtendedLaws.toChartAnalysisLaws) (pullback_bound_reductions_hold.outputMatrix outputMatrix.toExtendedLaws).1 (pullback_bound_reductions_hold.outputMatrix outputMatrix.toExtendedLaws).2
  (transported_sigma_continuous outputMatrix.toExtendedLaws) (transported_number_operator_expansion outputMatrix.toExtendedLaws) to_combined_input.analyticSupport (local_fiber_trivialization_of_inputs to_core_analytic_inputs)

theorem lattice_theta_bounded : latticeThetaBounded := operator_model_laws.GramCurvatureAssembly outputMatrix.FormFiber outputMatrix.FrameModel outputMatrix.C1 outputMatrix.fieldEmbedding to_core_analytic_inputs.holomorphicCharts to_core_analytic_inputs.cellDecomposition to_core_analytic_inputs.ProjectiveTangentTransport to_core_analytic_inputs.ProjectiveCurvatureBounds
  (operator_model_laws.primeSelection outputMatrix.FormFiber outputMatrix.HolomorphicFrameData to_core_analytic_inputs.holomorphicCharts to_core_analytic_inputs.cellDecomposition (operator_model_laws.canonicalClass to_core_analytic_inputs.twistOp to_core_analytic_inputs.commutatorTerm2 to_core_analytic_inputs.chartUnitDifference to_core_analytic_inputs.cellDecomposition
    (operator_model_laws.localTrivialization2 to_core_analytic_inputs.twistOp to_core_analytic_inputs.commutatorTerm2 to_core_analytic_inputs.modelExists2 to_core_analytic_inputs.commutatorTerm to_core_analytic_inputs.HolomorphicImplicitFunction to_core_analytic_inputs.localMatchingHolds) to_core_analytic_inputs.canonicalClassExists))

end ProjectiveVarieties2.OperatorModel
