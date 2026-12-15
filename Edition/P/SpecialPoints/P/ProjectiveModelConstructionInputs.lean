/- Reading edition
Assembles previously established results to obtain separating forms, equivariant families,
bounded fiber polynomials, and projective models from homogeneous coordinates.
-/

import P.SpecialPoints.O.OrderedLevelReductionAssembly
import P.PureShimura.P.PoincareSeriesModularity
import P.SpecialPoints.S.SeparatingFormsAndCosetFamilies
import P.SpecialPoints.P.PolynomialEncodingOfEquivariantFibers
import P.SpecialPoints.G.GlobalEquivariantFiberLifting
import P.SpecialPoints.A.AnalyticBranchesAndBoundedRepresentatives
import P.SpecialPoints.P.ProjectiveModelsAndClosedSetEquations
import P.SpecialPoints.A.AnalyticLiftingOfDistinctFactors
import P.SpecialPoints.B.BoundedFiberPolynomialReplacement
import P.SpecialPoints.C.CoordinateBoundsAcrossCongruenceLevels

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaEval.everyAtom
open FinitenessBranchBridge
variable (o : Hypotheses)
include o
theorem separating_forms_exist : SeparatingFormsExist := BasisChartInverses.separating_forms_exist (n_side_input o) (domain_automorphism_properties o) (lie_comparison o) (lie_domain_fact o) (analytic_frame_coordinates o) (canonical_heights_finiteness o) (projective_theta_image_invariance2 o)
  (chart_bound_scale o) (defining_matrix_height_bound3 o) (side_factor_family o) (finitely_generated_from_family o) (adapted_profile_scheme o) (aux_generator_input_fact o) (aux_lie_frame_input o) (finitely_generated_base o)
  (pow_div_auxiliary_input o)
theorem hSizeNonneg : EquivariantFamilyOfSeparatingForms := EquivariantFiberConstruction.hSizeNonneg (projective_theta_image_invariance2 o) (degree_height_comparison o) (canonical_heights_finiteness o)
theorem bounded_polynomial_data : BoundedFiberPolynomialExists := ProjectiveImageBounds.bounded_polynomial_data (projective_theta_image_invariance2 o) (ProjectiveImageBounds.equivariant_fiber_lift_exists2 ProjectiveImageBounds.shiftDerivation ProjectiveImageBounds.compare_of_coordinate_dependence (projective_theta_image_invariance2 o) (degree_height_comparison o) (model_valuation_lower_bound o) AnalyticBranchSelection.degree_le_of_bounded_shear)
  (model_valuation_lower_bound o) EquivariantFiberConstruction.sym ProjectiveImageBounds.shiftDerivation AnalyticBranchSelection.exists_common_evaluation_basis2
theorem projective_model_of_coordinates : ProjectiveModelOfCoordinates := ProjectiveModelDescent.projective_model_of_coordinates (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (automorphic_closed_set_criterion2 o) K.everyAtom.defectIdeal K.everyAtom.kerFixedField K.everyAtom.algebraic_height_properties
theorem htSpec (h : existsModelWithBounds) : existsModelWithFullBounds :=
  Q.H.importedPureModelHeightsProof (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_analytic_frame_coordinates o) (FinitenessProof.exists_bezout_on_zero_locus o) (theta_height_parallelogram_bounds4 o) ProjectiveModelDescent.cut2 h
end PureShimuraBounds2.ThetaEval.everyAtom
