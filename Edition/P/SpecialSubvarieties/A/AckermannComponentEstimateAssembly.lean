/- Reading edition
Combines auxiliary implications and estimates for a chosen parameter to derive the
conditional Ackermann level 26 component bound.
-/

import P.SpecialSubvarieties.C.CoreHypothesisBundle
import P.SpecialSubvarieties.Z.ZilberPinkHypothesisBundleProjections
import P.SpecialPoints.D.DomainBoundsAndExplicitConstantsAssembly
import P.SpecialSubvarieties.P.PolynomialSchemeBoundsFromOrthogonality
import P.SpecialPoints.B.BoundedHomogeneousImageEquations
import P.SpecialPoints.C.CompactRealizationOfClosurePoints
import P.SpecialPoints.H.HomogeneousIntegralityAndRationality

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 TwoVarietyReduction
theorem first_auxiliary_input (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.SchemeClassFromZeroBound :=
  PureShimuraBounds2.hBetaLe5.ProjectiveImageBounds.weightLevelSet
theorem four_input_implication (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.CompactRealizationReduction :=
  PureShimuraBounds2.hBetaLe5.ProjectiveImageBounds.controlledTensor
theorem four_input_consequence (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.CompactProjectiveRealization :=
  (four_input_implication o) (finitely_generated_base o) (model_valuation_upper_bound o) (model_valuation_lower_bound o) (weight_basis_independent o)
theorem paired_input_implication (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.ProjectiveClosureReduction :=
  PureShimuraBounds2.hBetaLe5.ProjectiveImageBounds.bounded_projective_closure_reduction
theorem second_paired_input (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.HomogeneousEquationDegreeCutoff :=
  PureShimuraBounds2.hBetaLe5.HomogeneousCoordinateAlgebra.hIL
theorem paired_input_consequence (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.BoundedProjectiveClosure :=
  (paired_input_implication o) (model_valuation_lower_bound o) (second_paired_input o)
theorem three_step_bound_of_parameter_data (o : Hypotheses) (S : Scheme2) (n : PureShimuraBounds2.J.HasBoundedEqualityExpansion S) : CoreHypotheses2 S :=
  ⟨n.2, FinitenessBranchBridge.flag_branch_scheme (height_bridge_holds o) S, hAnalytic2 (up PureShimuraBounds2.J.scaled_pair_bound_of_family_equation 16 900) (hAnalytic2 (up (PureShimuraBounds2.J.of_groundRelation n) 16 900) (hAnalytic2 (up (frame_valuation_conclusion o) 16 900) (up (source_torsion_level o S n) 16 900))),
    up (valuation_matrix_initial_frame o) 16 900, up (frame_theta_chart_combination o) 16 900, up (scheme_level_trace_bound o S n) 16 900, up (frame_integrality_transfer o) 16 900,
    up (frame_torsion_large_shift o) 16 900, up (frame_torsion_scheme_level o S n) 16 900, up (uniform_imported_inputs o S n) 16 900, up (period_coordinates_in_domain o) 16 900,
    up (uniform_scheme_period_bound o S n) 16 900, PureShimuraBounds2.HeightSizeComparisons.everyAtom.eventual_domain_and_chart_bounds (height_bridge_holds o), theta_chart_existence o, first_auxiliary_input o, four_input_consequence o, paired_input_consequence o,
    integral_descent_trace_bound o, integral_descent_base_case o, integral_descent_coefficient_bound o, integral_descent_denominator_bound o, directions_included o⟩
theorem importedMixedShimuraEffectiveBound (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : AckermannComponentBoundsForm := (PureShimuraBounds2.exists_choice_with_source (core_implication_chain ⟨h⟩)).elim fun S n => mid (three_step_bound_of_parameter_data ⟨h⟩ S n)
end ShimuraComponentBounds.J
