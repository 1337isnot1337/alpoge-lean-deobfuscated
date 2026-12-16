/- Reading edition
Combines smooth curve results to establish a common scheme setting and derives the
associated field properties, geometric inputs and height conclusions.
-/

import P.SurfaceInequalities.B.BmyMainConsequences
import P.SurfaceInequalities.M.MainAssemblyOfCurveResults
import P.SurfaceInequalities.E.ExplicitDegreeEightCurveExample

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

theorem scheme_base_of_smooth_curve_inputs : GaloisBasis :=
  have a := SmoothCurveData.all_ingredients.second_effective_companion (SmoothCurveData.curve_construction_steps.before SmoothCurveData.curve_prerequisites_assembly)
  have b := SmoothCurveData.WeightedCopyFamily.weighted_copy_family_properties SmoothCurveData.curve_geometry_inputs a MilnorWood2.ArithmeticModel.height_base_change
  have s := SmoothCurveData.WeightedCopyFamily.slope_one_ingredients
  have u := s.interpolation2 b
  have v := s.point_evaluation_fiber b u
  ⟨Inputs.scheme_inputs_hold, Inputs.point_bound_inputs.saturated_of_lift_base, Inputs.change, a.hLocalData9, a.hCompanion4, SmoothCurveData.curve_geometry_inputs.alpha3 a, b.exists_local_sheets_of_covering,
    SmoothCurveData.curve_geometry_inputs.nu5 a, s.siegel_lemma b, s.total_count b, s.height_lower b,
    SmoothCurveData.WeightedCopyFamily.effective_height_results.nodeInput, u, v, s.box_estimate2 b, s.column_bound b u v, s.gram_det b u v,
    s.nondegenerate_pair b⟩

theorem section_degree_node_rank_identities : SectionIdentities2 ∧ FrameDegreeProperties ∧ NodeIdentities2 ∧ RankEq2 :=
  ⟨section_identities scheme_base_of_smooth_curve_inputs, edge_expansion_corollary scheme_base_of_smooth_curve_inputs, node_identities scheme_base_of_smooth_curve_inputs, section_rank_formula scheme_base_of_smooth_curve_inputs⟩

theorem scheme_geometric_inputs : DegreeFormula ∧ SpreadGainIffThickness ∧ NodeCountModelCriterion ∧ LocalInvariantIdentities ∧ NodeSumHeightBound ∧ HeightBoundTransfer :=
  ⟨degree_formula scheme_base_of_smooth_curve_inputs, spread_gain_iff_thickness scheme_base_of_smooth_curve_inputs, model_node_count_criterion scheme_base_of_smooth_curve_inputs, local_invariant_identities scheme_base_of_smooth_curve_inputs, node_sum_height_bound scheme_base_of_smooth_curve_inputs, height_bound_transfer scheme_base_of_smooth_curve_inputs⟩

theorem row : AdmissibleBounds ∧ FinitelyManyCurvesWithThickNodes ∧ PointedCurveExistence :=
  main_conclusions scheme_base_of_smooth_curve_inputs reduction_index_support_vanishing BogomolovMiyaokaYauTheory.exact degree_difference_discriminant_bound height_bound_from_conductor_sum height_bound_from_conductor finitely_many_curves_with_gain spread_gain_examples_exist

theorem importedGlobalModelProof : GlobalModel2 := global_model_exists scheme_base_of_smooth_curve_inputs Inputs.final_consequence.1 Inputs.final_consequence.2.1

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
