/- Reading edition
Packages every auxiliary parameter estimate proved elsewhere into one record and derives
the universal polynomial statement from that record together with the series bound and
graded family action.
-/

import P.GeometricBounds.F.FiltrationTheoremAssembly
import P.GeometricBounds.L.LaurentSeriesGrowthEstimates
import P.GeometricBounds.I.IntegralClosureWitness
import P.GeometricBounds.B.BoundedDiscriminantPolynomials
import P.GeometricBounds.T.TranslatedEvaluatorAssembly
import P.GeometricBounds.S.SemigroupRelationConstruction
import P.GeometricBounds.B.BasisChangeCoefficientBounds
import P.GeometricBounds.P.PresentationSeminormBounds
import P.GeometricBounds.L.LaurentPairRootExistence
import P.GeometricBounds.B.BoundedFormEquationSystem
import P.GeometricBounds.R.RecursiveFiltrationConstruction
import P.GeometricBounds.M.MonomialNormalizationEstimate
import P.GeometricBounds.W.WeightedFamilyCutoffReduction
import P.GeometricBounds.F.FiniteStandardnessCriterion
import P.GeometricBounds.C.CellDecompositionAssembly
import P.GeometricBounds.U.UniversalStandardFiltration
import P.GeometricBounds.W.WeightedMatrixEigenvalueOrder

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

theorem system_bound_reduction_steps : SystemBoundReductionSteps where
  base_estimates := polynomial_lift_and_denominator_bounds
  hHeightScale4 := height_scale_estimates2
  hWittAux2 := semigroup_relations_of_height_bounds
  series_consequence := laurent_root_existence_and_bounds
  stage_estimates := recursive_filtration_construction
  zero := weighted_eigenvalue_order_bound
  base_case2 := cutoff_bound_of_order_bound
  trunc := finite_standardness_criterion
  action_estimates := universal_standard_filtration
  series_action_bound := monomial_normalization_of_estimates
  series_action_aux := basis_change_coefficient_bounds
  cell_stage_estimates := integral_closure_witness_criterion
  truncation_estimates := bounded_form_equations
  stage_action_bound := bounded_discriminant_polynomials
  cell_estimates := assemble_translated_evaluator
  Lemmas2 := systemBoundReduction_holds

theorem Lemmas2 : ExistsBoundedSystem := system_bound_reduction_steps.top LaurentFiltrations.gradedFamily.order_zero_constant_coeff LaurentFiltrations.gradedFamily

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
