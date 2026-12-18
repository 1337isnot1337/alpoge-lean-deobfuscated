/- Reading edition
Instantiates the core and imported model packages to extract individual consequences, such
as a multiplicity degree bound, disc transcendence, exceptional locus and minimal Lie
data, from the remaining hypothesis bundles.
-/

import Mathlib
import P.MixedShimura.A.AssembledInputPackages
import P.Siegel.M.ModerateGrowthSubalgebra
import P.Siegel.F.FibreInterpolationAndFinalBranch
import P.Siegel.E.EquivariantDerivativeAndAdmissibleAlgebra
import P.Siegel.C.CoverLieAndRepresentationAssembly
import P.Siegel.A.AlgebraicityCongruenceAndAssembly
import P.Siegel.U.UniformizationCoveringSections
import P.Siegel.A.AnalyticInverseAndImplicitRoots
import P.Siegel.C.ConnectedPolynomialComplement
import P.Siegel.L.LaplacianAndUpperHalfPlaneSchwarzPick
import P.Siegel.R.RealSpanRationalFunctionals
import P.Siegel.R.RationalProjectionOfInvariants
import P.Siegel.A.AdjointSpanLieSubalgebra
import P.Siegel.S.SymplecticLieSpanClosure
import P.Siegel.S.SelfAdjointNilpotentKernels
import P.Siegel.A.AnticommutantRankConstancy
import P.Siegel.R.RealMatrixEvaluationInjectivity
import P.Siegel.C.CommutatorNormalizationDescent
import P.Siegel.A.AnalyticLinearOdeUniqueness
import P.Siegel.M.MatrixValuedAlgebraicDerivatives
import P.Siegel.L.LogarithmicDerivativeAlongCurves
import P.Siegel.A.AlgebraicClosurePropertiesAndSpans
import P.Siegel.M.MatrixFormDerivativeStructure
import P.Siegel.M.MatrixOdeConjugationInvariance
import P.Siegel.F.FlagDerivativeVanishing
import P.Siegel.F.FlagRankDimensionBound
import P.Siegel.S.SolutionCoverOfMatchedLocus
import P.Siegel.L.LocalSolutionViaImplicitFunction
import P.Siegel.C.CompactFundamentalSetForSolutions
import P.Siegel.L.LocalBranchesCoverSolutions
import P.Siegel.C.ConnectedComponentStabilizerCover
import P.Siegel.A.AdjointRepresentationHodgeForm
import P.Siegel.B.BlockDiagonalRepresentationExtension
import P.Siegel.S.SiegelPointComplexStructure
import P.Siegel.S.SiegelSpaceActionWellDefined
import P.Siegel.S.SiegelActionCocycle
import P.Siegel.S.SiegelDomainAnalyticity
import P.Siegel.C.ComplexStructureDerivative
import P.Siegel.L.LogGramDetLaplacian
import P.Siegel.P.ProjectionTraceNonnegativity
import P.Siegel.S.SlowGrowthLocalMaxConstancy
import P.Siegel.S.SchwarzPickEntryBounds
import P.Siegel.I.IntegerLatticeBasisMatrices
import P.Siegel.L.LogGramDetAnalyticAssembly
import P.Siegel.M.ModularActionInverseAndStripBound
import P.Siegel.C.ConstancyOfSupremumHeight
import P.Siegel.A.AnalyticSectionInLevelSet
import P.Siegel.L.LevelSetAnalyticCoordinates
import P.Siegel.A.AlgebraicFunctionIdentityPrinciple
import P.Siegel.L.LineRestrictionExpansion
import P.Siegel.A.AlgebraicAnalyticFunctionDomain
import P.Siegel.T.TranscendenceBasisForFunctionFamilies
import P.Siegel.S.SquarefreeRadicalPolynomials
import P.Siegel.D.DerivativesOfAlgebraicFunctions
import P.Siegel.N.NormalizedEvaluationExistence
import P.Siegel.I.ImplicitDataConstruction
import P.Siegel.S.SectionDataConstruction
import P.Siegel.A.AlgebraicSectionDataProperties
import P.Siegel.S.SectionTransitionMatrixAlgebraicity
import P.Siegel.M.MonodromyConjugationInvariance
import P.Siegel.C.CommutatorSpanInHolonomy
import P.Siegel.L.LieConditionPropagationAlongArcs
import P.Siegel.Z.ZeroDivisorDichotomyOnSolutions
import P.Siegel.Z.ZariskiClosureFibreLift
import P.Siegel.A.AnalyticSectionThroughClosedSet
import P.Siegel.T.ThetaPolynomialHomogenization
import P.Siegel.P.PrimeIdealOfIrreducibleThetaLocus
import P.Siegel.S.SymplecticPeriodLieAlgebra
import P.Siegel.A.AnalyticityOfExponentialSums
import P.Siegel.T.ThetaFunctionAnalyticity
import P.Siegel.T.ThetaGrowthBounds
import P.Siegel.R.RationalPointIdentityPrinciple
import P.Siegel.M.ModerateGrowthFunctionAlgebra
import P.Siegel.S.SiegelPointSizeBounds
import P.Siegel.T.ThetaCharacteristicPeriodicity
import P.Siegel.T.ThetaTransformationLaw
import P.Siegel.G.GradientNondegeneracyAssembly
import P.Siegel.A.AutomorphicMatrixLevelReduction
import P.Siegel.T.ThetaModularityFromAuxiliary
import P.Siegel.T.ThetaUniformizationAssemblyPart2
import P.Siegel.R.RatioImmersionOfThetaCoordinates
import P.Siegel.T.TranscendenceDegreeDependence
import P.Siegel.C.ClosureUnderPolynomialOperations
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem siegel_analyticUniformization_core : Siegel2.AnalyticUniformization.Core where
  u1 := Siegel2.AnalyticUniformization.place_extension
  hLeMul3 := Siegel2.AnalyticUniformization.inverse_det_deriv_from_calculus
  hFirstCond := Siegel2.AnalyticUniformization.complex_structure_of_siegel_point
  hSum8 := Siegel2.AnalyticUniformization.siegel_action_properties
  action_identities_hold := Siegel2.AnalyticUniformization.action_cocycle_from_calculus
  hStep53 := Siegel2.AnalyticUniformization.siegel_analyticity_proof
  hFixed53 := Siegel2.AnalyticUniformization.complex_structure_deriv_from_inputs
  hUniform12 := Siegel2.AnalyticUniformization.adjoint_representation_exists
  hsum := Siegel2.AnalyticUniformization.block_diagonal_representation_exists
  projected_imaginary_flow_bound := Siegel2.AnalyticUniformization.projection_trace_nonneg_proof
  k1_2 := Siegel2.AnalyticUniformization.log_gram_det_laplacian_pairs
  hMulDBound := Siegel2.AnalyticUniformization.laplacian_basic_facts_proof
  k2 := Siegel2.AnalyticUniformization.constancy_of_slow_growth
  hLogMulDLe := Siegel2.AnalyticUniformization.schwarz_pick_upper_half_plane_proof
  hLower8 := Siegel2.AnalyticUniformization.imag_bound_from_schwarz_pick
  c0 := Siegel2.AnalyticUniformization.analytic_implicit_root_proof
  hUniformizationInput := Siegel2.AnalyticUniformization.inverse_function_theorem_proof
  hAuxResult := Siegel2.AnalyticUniformization.matched_implicit_function_proof
  hEntropyLe3 := Siegel2.AnalyticUniformization.matched_compact_fundamental_set
  hEntropyAux := Siegel2.AnalyticUniformization.local_branches_cover_proof
  c1 := Siegel2.AnalyticUniformization.matched_locus_is_cover
  hUniformization := Siegel2.AnalyticUniformization.polynomial_complement_connected_proof
  hAnalyticInput2 := Siegel2.AnalyticUniformization.connected_component_covering
  hRecursiveBound := Siegel2.AnalyticUniformization.H.preconnected_induction
  hModelInput := Siegel2.AnalyticUniformization.H.connected_extends
  coveringMap_holds := Siegel2.AnalyticUniformization.H.uniformization_holds2
  analyticContinuation_holds := Siegel2.AnalyticUniformization.H.lift_extends
  hThetaMulLe := Siegel2.AnalyticUniformization.lattice_basis_proof
  hThetaMulUpper := Siegel2.AnalyticUniformization.log_gram_det_from_inputs
  hOperatorInput := Siegel2.AnalyticUniformization.modular_action_main_assembly
  hAnalyticAux3 := Siegel2.AnalyticUniformization.heightSup_constant_proof
  hUniformizationAux := Siegel2.AnalyticUniformization.exists_analytic_section_in_level_set
  hAnalyticControl := Siegel2.AnalyticUniformization.level_set_points_coincide
  hMatrixInput4 := Siegel2.AnalyticUniformization.real_span_rational_criterion
  hMatrixAux3 := Siegel2.AnalyticUniformization.rational_projection_preserves_invariance
  hRigidity := Siegel2.AnalyticUniformization.rational_lie_subalgebra_exists
  routingDepth := Siegel2.AnalyticUniformization.span_closed_bracket_and_symplectic
  a3 := Siegel2.AnalyticUniformization.exists_holomorphic_locus_chart
  hDerivationInput := Siegel2.AnalyticUniformization.finrank_anticommutant_constant_proof
  hDescentInput := Siegel2.AnalyticUniformization.real_eval_linear_injective
  hShiftEq11 := Siegel2.AnalyticUniformization.derivation_descent_proof
  n0 := Siegel2.AnalyticUniformization.R.theta_translate_norm_bounds3
  n1 := Siegel2.AnalyticUniformization.noetherian_dimension_theory
  hInputA2 := Siegel2.AnalyticUniformization.line_restriction_from_inputs
  hRayInput := Siegel2.AnalyticUniformization.zero_product_algebraic_proof
  hUniformization2 := Siegel2.AnalyticUniformization.transcendence_basis_exists
  hAnalyticInput3 := Siegel2.AnalyticUniformization.radical_polynomial_family_exists
  hPeriod2 := Siegel2.AnalyticUniformization.derivative_algebraicity_proof
  hPeriod3 := Siegel2.AnalyticUniformization.curve_extension_holds
  hAnalyticComparison := Siegel2.AnalyticUniformization.tangent_derivative_holds
  hComparisonAux3 := Siegel2.AnalyticUniformization.local_nonvanishing_holds
  hSmallInput := Siegel2.AnalyticUniformization.tangent_lift_holds2
  hSmall := Siegel2.AnalyticUniformization.block_derivative_formula_holds
  exists_injective_family_of_distinct_fibers := Siegel2.AnalyticUniformization.linear_ode_zero_uniqueness_proof
  hUniform4 := Siegel2.AnalyticUniformization.log_derivative_matrix_proof
  hPeriodic3 := Siegel2.AnalyticUniformization.maximal_independent_reduction
  hMonodromy := Siegel2.AnalyticUniformization.matrix_form_derivative_structure
  b1 := Siegel2.AnalyticUniformization.matrix_differential_assembly_proof
  b2 := Siegel2.AnalyticUniformization.conjugation_invariance_theorem
  hFrame11 := Siegel2.AnalyticUniformization.local_matrix_bound_holds
  hFrameBound2 := Siegel2.AnalyticUniformization.evaluation_rank_bound_proof
  t1 := Siegel2.AnalyticUniformization.local_core_holds
  t2 := Siegel2.AnalyticUniformization.algebraic_size_bounds_holds2
  hEstimate13 := Siegel2.AnalyticUniformization.lie_condition_propagates_along_arc
theorem importedModel_instance : Siegel2.AnalyticUniformization.ImportedModel where
  hUniformizationBound := Siegel2.AnalyticUniformization.exp_series_analyticity_proof
  hHeightInput := Siegel2.AnalyticUniformization.theta_analytic_from_exp_series
  hCommonInput := Siegel2.AnalyticUniformization.theta_growth_from_analytic
  hLinearVanish := Siegel2.AnalyticUniformization.analytic_eq_zero_of_vanish_on_rationals
  hLayerInput := Siegel2.AnalyticUniformization.moderate_growth_subalgebra_exists
  hLayeredIndex := Siegel2.AnalyticUniformization.size_bounds_from_inputs
  hWittFamily := Siegel2.AnalyticUniformization.coordinate_identity
  hFamilyInput2 := Siegel2.AnalyticUniformization.theta_transformation_proof
  hFamilyAux9 := Siegel2.AnalyticUniformization.gradient_nondegeneracy_from_inputs
  hTermDOne := Siegel2.AnalyticUniformization.automorphic_matrix_proof
  hBoundOne2 := Siegel2.AnalyticUniformization.theta_modularity_from_aux
  base_ad_cube_mul_vec := Siegel2.AnalyticUniformization.ratio_immersion_proof
  rho_inv_mul_rho := Siegel2.AnalyticUniformization.uniformization_from_theta_proof
  full := Siegel2.AnalyticUniformization.period_lie_algebra_from_inputs
  hModelAux3 := Siegel2.AnalyticUniformization.analytic_zero_divisor_dichotomy
  f1 := Siegel2.AnalyticUniformization.zariski_closure_fibre_lift_proof
  f2 := Siegel2.AnalyticUniformization.R.binaryField_holds
  hCombined3 := Siegel2.AnalyticUniformization.analytic_section_through_closed_set
  hSpec12 := Siegel2.AnalyticUniformization.ladder_compactness_holds
  hWeight4 := Siegel2.AnalyticUniformization.prime_ideal_realization

theorem multiplicity_degree_bound_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MixedShimura2.ClosedZeroLocusOfGrowthBound := fun G l k b => (analytic_inputs siegel_analyticUniformization_core importedModel_instance G l k b).1.hAssembled
theorem disc_transcendence_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MixedShimura2.ClosedZeroLocusOfGrowthBound → MixedShimura2.DiscTranscendenceStatement := fun G l k b _ => (analytic_inputs siegel_analyticUniformization_core importedModel_instance G l k b).1.hPowResult
theorem exceptional_locus_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MixedShimura2.ClosedZeroLocusOfGrowthBound → MixedShimura2.DiscTranscendenceStatement → MixedShimura2.ExceptionalLocusStatement := fun G l k b _ _ => (analytic_inputs siegel_analyticUniformization_core importedModel_instance G l k b).1.hMatrixResult
theorem final_statement_of_inputs2 : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MixedShimura2.ClosedZeroLocusOfGrowthBound → MixedShimura2.DiscTranscendenceStatement → MixedShimura2.ExceptionalLocusStatement → MixedShimura2.AnalyticChartCoverStatement :=
  fun G l k b _ _ _ => (analytic_inputs siegel_analyticUniformization_core importedModel_instance G l k b).1.hMainResult
theorem minimal_lie_data_exists_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MinimalLieDataExists := fun G l k b => (analytic_inputs siegel_analyticUniformization_core importedModel_instance G l k b).2.1
theorem minimal_lie_least_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MinimalLieAlgebraLeast := fun G l k b => (analytic_inputs siegel_analyticUniformization_core importedModel_instance G l k b).2.2.1
theorem all_statements_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations ∧ MinimalLieDataExists ∧ MinimalLieAlgebraLeast ∧ BoundedDegreeAlgebraicRelations := analytic_inputs siegel_analyticUniformization_core importedModel_instance

end MixedShimura2.AnalyticUniformization
