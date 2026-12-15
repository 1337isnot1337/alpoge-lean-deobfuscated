/- Reading edition
Assembles the component results into a common structure and extracts both the existence of
the required linear maps and the disk chain hyperbolicity theorem.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework
import P.Hypersurfaces.P.PolynomialEvaluationOnCommutingFamilies
import P.Hypersurfaces.W.WeightedSquareSummableCoefficients
import P.Hypersurfaces.W.WeightedCoefficientOperatorLifts
import P.Hypersurfaces.L.LadderOperatorAndCutoffRelations
import P.Hypersurfaces.D.DegreeCutoffConvergenceAndGeneration
import P.Hypersurfaces.C.CompactnessFromLadderOperatorBounds
import P.Hypersurfaces.D.DiagonalCoefficientFunctional
import P.Hypersurfaces.F.FiniteFermionicOperatorModel
import P.Hypersurfaces.G.GaussianFiltrationModelConstruction
import P.Hypersurfaces.G.GalerkinSurjectivityForOperatorSquares
import P.Hypersurfaces.H.HarmonicProjectionAndGreenOperator
import P.Hypersurfaces.H.HarmonicPerturbationSeriesEstimates
import P.Hypersurfaces.H.HarmonicTransferUnderPerturbation
import P.Hypersurfaces.H.HarmonicPerturbationNormBound
import P.Hypersurfaces.P.PerturbedPairingCubicRemainder
import P.Hypersurfaces.H.HomogeneousCoefficientSizeEstimates
import P.Hypersurfaces.M.MultilinearFormBoundsAndAnalyticity
import P.Hypersurfaces.S.SmoothnessAndJacobianIdealPowers
import P.Hypersurfaces.S.SmoothFormGradientStability
import P.Hypersurfaces.H.HomogeneousFormLineReduction
import P.Hypersurfaces.L.LinearSubstitutionLaws
import P.Hypersurfaces.A.AnalyticMatrixSubstitutionCalculus
import P.Hypersurfaces.P.PolynomialGrowthControlledByGradient
import P.Hypersurfaces.A.AdjointPairsAndNormBounds
import P.Hypersurfaces.P.PolynomialOperatorAnticommutators
import P.Hypersurfaces.A.AdjointSumsAndDiracOperators
import P.Hypersurfaces.C.CliffordTypeOperatorSums
import P.Hypersurfaces.C.ComplexGaussianMonomialMomentsPart2
import P.Hypersurfaces.V.VacuumMonomialInnerProducts
import P.Hypersurfaces.F.FiniteLevelPolynomialGeneration
import P.Hypersurfaces.G.GaussianTransferToOperatorBounds
import P.Hypersurfaces.P.PolynomialOperatorGraphNormBounds
import P.Hypersurfaces.U.UniformBoundsForPerturbedOperators
import P.Hypersurfaces.B.BoundedOperatorClassesAndHodge
import P.Hypersurfaces.F.FactorialWeightsAndDerivationIntertwining
import P.Hypersurfaces.C.ClosednessFromCommutingOperators
import P.Hypersurfaces.H.HarmonicFrameMatrixRepresentation
import P.Hypersurfaces.O.OrthonormalFramesForHarmonicProjection
import P.Hypersurfaces.F.FinalAssemblyOfOperatorModelResults
import P.Hypersurfaces.F.FrobeniusNormOfComplexMatrices
import P.Hypersurfaces.G.GramDeterminantEstimateCollection
import P.Hypersurfaces.M.MatrixConjugationCommutatorEstimate
import P.Hypersurfaces.N.NilpotentMatrixCommutatorLowerBound
import P.Hypersurfaces.C.CommutatorWeightedDeterminantBound
import P.Hypersurfaces.A.AnalyticSupportFromDeterminantErrors
import P.Hypersurfaces.C.CommutatorPerturbationEstimates
import P.Hypersurfaces.C.ContinuityOfMatrixThetaPairings
import P.Hypersurfaces.E.EuclideanMetricFromMatrixEstimates
import P.Hypersurfaces.L.LogarithmicDiskBarrier
import P.Hypersurfaces.D.DiskBoundFromAnalyticSupports
import P.Hypersurfaces.L.LiouvilleViaWeightedMaxima
import P.Hypersurfaces.M.MetricDerivativeBoundOnDisks
import P.Hypersurfaces.T.ThetaNormAlongEntireMatrixPaths
import P.Hypersurfaces.L.LinearSubstitutionMetricInvariance
import P.Hypersurfaces.S.SmoothFormOrbitsAreClosed
import P.Hypersurfaces.U.UniformLiftModuloOrbitTangents
import P.Hypersurfaces.L.LocalOrbitDistanceAlongDisks
import P.Hypersurfaces.H.HyperbolicityFromLocalOrbitControl

namespace SmoothHypersurfaces2

theorem OperatorModel.jet_index : OperatorModel.FoundationalLaws where
  modelBound2 := OperatorModel.exists_aeval_of_pairwise_commute
  Weighted3 := OperatorModel.exists_weighted_coefficient_space
  modelInput2 := OperatorModel.exists_coefficient_operators
  degreeData2 := OperatorModel.ladder_relations_of_coefficients
  hFour4 := OperatorModel.cutoff_properties_of_coefficients
  LadderCompactness := OperatorModel.compactness_from_ladder_bounds
  DiagonalCoefficientSums := OperatorModel.signed_sum_product
  FermionicMatrices := OperatorModel.exists_fermionic_model
  operatorChain := OperatorModel.assemble_gaussian_filtration_model
  hOneLe11 := OperatorModel.exists_coercive_surjective_cutoff
  G2 := OperatorModel.hodge_data_of_surjective_perturbation
  seriesInput := OperatorModel.series_bound
  harmonicTransfer := OperatorModel.harmonic_transfer_of_series_bounds
  EstimateFacts := OperatorModel.perturbed_norm_sq_bound
  OperatorBounds := OperatorModel.perturbed_pairing_cubic_bound
  hEstimate14 := OperatorModel.homogeneous_coefficient_estimates
  A1 := OperatorModel.bilinear_bounds_and_analyticity
  A2 := OperatorModel.smoothness_and_jacobian_powers
  hHost := OperatorModel.smooth_form_gradient_stability
  form_line_reduction := OperatorModel.form_line_reduction_of_smoothness
  LinearSubst := OperatorModel.subst_laws_hold
  JacobianTransfer := OperatorModel.substitution_calculus_of_coeff_bounds
  CanonicalFormConstruction := OperatorModel.pointwise_bound_of_gradient_stability
  K1 := OperatorModel.model_axioms_hold
  K2 := OperatorModel.laplacian_identities_of_model_laws
  ProductExpansionNormBounds := OperatorModel.operator_pair_properties
  CliffordSums := OperatorModel.shift_relations_of_model
  delBarIds := OperatorModel.exists_complex_gaussian_moments
  E2 := OperatorModel.vacuum_inner_of_model_laws
  levelEstimates := OperatorModel.level_estimates_of_box_estimates
  operatorBound := OperatorModel.operator_bound_of_pointwise_bound
  integralEstimate := OperatorModel.graph_bounds_of_polynomial_estimates
  E6 := OperatorModel.uniform_operator_bounds
  E7 := OperatorModel.hodge_decomposition_exists
  hNPos4 := OperatorModel.weyl_representation_of_model
  N2 := OperatorModel.closed_of_box_and_commuting_eval
  T1 := OperatorModel.frame_matrices_commute_nilpotent
  hMulLe17 := OperatorModel.frames_of_hodge_bounds
  AuxInequalities := OperatorModel.main_theorem_of_components
  M0 := OperatorModel.matrix_frobenius_facts
  firstModel := OperatorModel.gram_determinant_properties
  M2 := OperatorModel.conjugation_bound_of_matrix_norms
  hCubeMul := OperatorModel.nilpotent_bound_of_matrix_norms
  auxRoute := OperatorModel.weighted_pairing_det_bound
  analyticSupport := OperatorModel.analytic_determinant_support
  NormBounds5 := OperatorModel.perturbation_commutator_estimate
  codeBound := OperatorModel.theta_pairing_continuity
  codeBounds := OperatorModel.euclidean_metric_of_matrix_theta
  S0 := OperatorModel.log_support_rules
  S1 := OperatorModel.schwarz_disk_bound_of_support_rules
  WeightedMaximum := OperatorModel.liouville_of_support_rules
  codeSizeRoute := OperatorModel.metric_disk_derivative_bound
  substNorm := OperatorModel.theta_norm_invariant_entire_path
  SubstitutionInvariance := OperatorModel.pairing_invariant_of_path_norm
  OrbitClosedness := OperatorModel.smooth_limits_are_equivalent
  TangentLift := OperatorModel.uniform_lift_mod_tangent
  OrbitDistance := OperatorModel.local_orbit_distance_bound
  combine6 := OperatorModel.hyperbolicity_of_local_orbit_bound

theorem smooth_hypersurfaces_result : ExistsInvariantFormMetric := OperatorModel.jet_index.smooth_hypersurfaces_result

theorem hyperbolic : Hyperbolic2 := OperatorModel.jet_index.hyperbolic

end SmoothHypersurfaces2
