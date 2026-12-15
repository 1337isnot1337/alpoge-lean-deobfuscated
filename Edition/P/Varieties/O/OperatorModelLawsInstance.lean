/- Reading edition
Provides the operator model law bundle from component lemmas and derives the traced matrix
height bound in the case a equal to one and b equal to zero.
-/

import P.Varieties.I.ImportedBoundsAssembly
import P.Varieties.F.FubiniStudyFormAndPullbackMetric
import P.Varieties.P.ProjectorRankOneAndChartLifts
import P.Varieties.L.LocalGraphParametrization
import P.Varieties.G.GraphChartConstruction
import P.Varieties.P.ProjectiveVarietyChartCompactness
import P.Varieties.A.AntilinearPartAndChartTransitions
import P.Varieties.T.TangentLiftBeltramiLinearity
import P.Varieties.H.HolomorphicParametricImplicitFunction
import P.Varieties.L.LocalMatchingStability
import P.Varieties.P.ProjectorEmbeddingStability
import P.Varieties.C.ConnectionFormChartTransformation
import P.Varieties.D.DeformationVectorFieldLifts
import P.Varieties.P.ProjectiveEmbeddingTransfer
import P.Varieties.P.ProjectiveTangentTransport
import P.Varieties.H.HermitianLineDerivativeCalculus
import P.Varieties.P.ProjectiveMetricSecondFormBound
import P.Varieties.D.DegreeOneCanonicalForm
import P.Varieties.A.AnalyticLiftExtension
import P.Varieties.F.FormModelAssemblyStep
import P.Varieties.D.DeformationAssemblyStep
import P.Varieties.G.GramCurvatureAssembly
import P.Varieties.L.LatticeThetaFromLocalExactness
import P.Varieties.H.HolomorphicImpliesAnalytic

namespace ProjectiveVarieties2

theorem OperatorModel.operator_model_laws : OperatorModel.ProjectiveDeformationReduction where
  twistOp := by first | exact OperatorModel.pullback_metric_facts_hold | exact OperatorModel.pullback_metric_facts_hold OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  commutatorTerm2 := by first | exact OperatorModel.lift_chart_compatibility_holds | exact OperatorModel.lift_chart_compatibility_holds OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  modelExists2 := by first | exact OperatorModel.local_graph_param_exists | exact OperatorModel.local_graph_param_exists OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  commutatorTerm := by first | exact OperatorModel.graph_gives_charts_holds | exact OperatorModel.graph_gives_charts_holds OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  holomorphicCharts := by first | exact OperatorModel.holomorphic_charts_from_cone_assembly | exact OperatorModel.holomorphic_charts_from_cone_assembly OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  chartUnitDifference := by first | exact OperatorModel.chart_forms_differ_by_unit_of_analytic | exact OperatorModel.chart_forms_differ_by_unit_of_analytic OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  cellDecomposition := by first | exact OperatorModel.cell_decomposition_from_height_tails | exact OperatorModel.cell_decomposition_from_height_tails OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  HolomorphicImplicitFunction := by first | exact OperatorModel.parametric_implicit_function_holds | exact OperatorModel.parametric_implicit_function_holds OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  localMatchingHolds := by first | exact OperatorModel.local_matching_stability_proof | exact OperatorModel.local_matching_stability_proof OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  localTrivialization2 := by first | exact OperatorModel.local_trivialization_exists | exact OperatorModel.local_trivialization_exists OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  canonicalClassExists := by first | exact OperatorModel.smooth_canonical_class_of_facts | exact OperatorModel.smooth_canonical_class_of_facts OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  canonicalClass := by first | exact OperatorModel.smooth_canonical_class_of_trivialization | exact OperatorModel.smooth_canonical_class_of_trivialization OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  embeddingTransfer := by first | exact OperatorModel.embedding_transfer_of_hypotheses | exact OperatorModel.embedding_transfer_of_hypotheses OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  ProjectiveTangentTransport := by first | exact OperatorModel.tangent_field_transport_assembly | exact OperatorModel.tangent_field_transport_assembly OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  tangentDeriv := by first | exact OperatorModel.immersion_metric_consequence | exact OperatorModel.immersion_metric_consequence OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  ProjectiveCurvatureBounds := by first | exact OperatorModel.curvature_bound_assembly | exact OperatorModel.curvature_bound_assembly OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  DegreeOneCanonicalForm := by first | exact OperatorModel.degree_one_form_exists | exact OperatorModel.degree_one_form_exists OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  analyticLiftExtension := by first | exact OperatorModel.analytic_lift_extension_holds | exact OperatorModel.analytic_lift_extension_holds OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  modelsInput := by first | exact OperatorModel.form_model_assembly_of_inputs | exact OperatorModel.form_model_assembly_of_inputs OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  primeSelection := by first | exact OperatorModel.deformation_assembly_of_inputs | exact OperatorModel.deformation_assembly_of_inputs OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  GramCurvatureAssembly := by first | exact OperatorModel.curvature_bound_of_components | exact OperatorModel.curvature_bound_of_components OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  Smoothness := by first | exact OperatorModel.lattice_theta_satisfies_of_inputs | exact OperatorModel.lattice_theta_satisfies_of_inputs OperatorModel.out.toExtendedLaws.toChartAnalysisLaws
  operatorModel2 := by first | exact OperatorModel.holomorphic_implies_analytic_proof | exact OperatorModel.holomorphic_implies_analytic_proof OperatorModel.out.toExtendedLaws.toChartAnalysisLaws

theorem form_metric_exists_base : ExistsInvariantFormMetric 1 0 :=
  OperatorModel.operator_model_laws.smooth_hypersurfaces_result OperatorModel.outputMatrix.hOneLe11 OperatorModel.outputMatrix.C1 OperatorModel.outputMatrix.fieldEmbedding OperatorModel.outputMatrix.modelsExist OperatorModel.outputMatrix.FormFiber OperatorModel.outputMatrix.FrameModel OperatorModel.outputMatrix.HolomorphicFrameData OperatorModel.outputMatrix.boundedForms

end ProjectiveVarieties2
