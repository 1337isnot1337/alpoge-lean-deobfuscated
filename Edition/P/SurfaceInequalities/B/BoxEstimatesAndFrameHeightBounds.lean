/- Reading edition
Assembles interpolation and bounded-fiber box estimates, proves a linear height bound for
frame data and combines additional geometric hypotheses into paired conclusions.
-/

import P.SurfaceInequalities.C.CurveEstimateAndOrbitAssembly
import P.SurfaceInequalities.L.LocalWeightedEstimatesAssembly
import P.SurfaceInequalities.A.AdmissibleScaleParameterChoice
import P.SurfaceInequalities.F.FinalBoundFromChartReduction
import P.SurfaceInequalities.L.LocalMultiplicityDataAssembly
import P.SurfaceInequalities.G.GlobalBoundFromLocalDrop
import P.SurfaceInequalities.U.UniformDegreeBoundsFromLocalWeights
import P.SurfaceInequalities.L.LocalWeightSpreadPenalty

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open TangentFrame Inputs

theorem boxEstimates_holds : HasDefinableGraph.BoxEstimates :=
  HasDefinableGraph.additionLawsExistIff point_bound_inputs.degreeSub point_bound_inputs.tail4 (mainInputs_holds.additionLawsExistIff point_bound_inputs) place_properties
    (CurveModuli.ResidueCriterionForApproximation.done point_bound_inputs.degreeSub point_bound_inputs.saturated_of_lift_base point_bound_inputs.tail4)

theorem bounded_fibers_box_estimates : HasBoundedFibers.BoxEstimates := HasBoundedFibers.additionLawsExistIff point_bound_inputs.saturated_of_lift_base point_bound_inputs.compat11 (mainInputs_holds.additionLawsExistIff point_bound_inputs)

theorem wide_scale_of_dependence (s : hasBasicBound.logDifferentialDependence) : GlobalBoundOfLocalDrop :=
  LocalDropAssembly.IsAdmissible9.done point_bound_inputs (ExistsParameterWitness.done point_bound_inputs) s intersection_and_saturation_bounds.1 intersection_and_saturation_bounds.2.1 intersection_and_saturation_bounds.2.2

theorem combine_wide_scale_and_polynomials (f : GlobalBoundOfLocalDrop) (d : ChartDerivationReduction) : UniformWeightedVolumeBound :=
  have v := mainInputs_holds.additionLawsExistIff point_bound_inputs
  final_bound_of_chart_reduction point_bound_inputs.saturated_of_lift_base v d (CyclicGraphData.IsAdmissible9.done point_bound_inputs (ValuedFunctionFields.Assembly6.done ValuedFunctionFields.block_data).2.2.1 v place_properties boxEstimates_holds
    bounded_fibers_box_estimates (Loc.weighted_local_estimates_of_inputs (Loc.jump_iterate_property point_bound_inputs (ExistsParameterWitness.done point_bound_inputs) v)) f)

open CyclicGraphData in
theorem badPrime : CyclicGraphData.LatticeEstimates :=
  have v := mainInputs_holds.additionLawsExistIff point_bound_inputs
  have re := consequence_of_power_relation point_bound_inputs.saturated_of_lift_base v.exists_order_set_card_eq_finrank
  have hSat := point_bounds_of_integral_inputs point_bound_inputs.saturated_of_lift_base v.init3 re (weighted_norm_lower_bound_holds point_bound_inputs.saturated_of_lift_base v re)
    (valued_estimate_of_regular point_bound_inputs.saturated_of_lift_base v v.growth6 (coeff_valuation_estimate_holds v.poly) re)
  have en := exists_finite_coeff_parametrisation point_bound_inputs.saturated_of_lift_base v.exists_order_set_card_eq_finrank
  have hPlaceV := product_formula_axioms_holds v.init3 place_properties
  have hPlaceAux := branch_estimate_of_jet_index point_bound_inputs.saturated_of_lift_base v.exists_order_set_card_eq_finrank boxEstimates_holds.augmentedJacobian4
  upper_bound_of_auxiliary_estimates place_properties boxEstimates_holds.augmentedJacobian4 hSat en hPlaceV (offdiag_log_constant_bound place_properties hPlaceV) hPlaceAux
    (exists_finite_level boxEstimates_holds bounded_fibers_box_estimates en (offdiag_height_bound_of_box_estimates boxEstimates_holds (log_ratio_definability_holds boxEstimates_holds)) hPlaceAux)

open HodgeIndexProperty in
theorem combine_jacobian_orbits_and_bounds (g : HodgeIndexProperty.ArithmeticPrerequisites) (p : ∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g) (b : UniformWeightedVolumeBound) : HodgeIndexProperty.UniformShiftedDegreeBounds :=
  have tr := branch_taylor_bound_step_holds g.saturated_of_lift_base g.val g.valuationData3.eq progression_interpolation_holds
  have lo := valuation_gradient_step_holds g.place (nonarch_integrality_step_holds g.val g.valuation2 tr)
    (archimedean_mass_step_holds g.val (archimedean_pointwise_step_holds g.val tr (taylor_vanishing_at_branch_holds g.saturated_of_lift_base g.val) complex_polynomial_pointwise_holds) uniform_parameters_step_holds) finite_field_model_step_holds (branch_separation_step_holds g.place)
    (place_normalization_step_holds g.saturated_of_lift_base g.valuationData3.eq (grid_point_count_holds g.saturated_of_lift_base g.val) det_normalization_step_holds)
  have hSchemeHold := embedding_sum_eq_of_restriction g.scheme_inputs_hold
  have hMain := curve_bound_iff_frame_bound g.saturated_of_lift_base g.place g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyData g.varietyBounds g.valuationExtension g.schemeExtension hSchemeHold
  have ex := curve_field_embedding_after_base_change g.scheme_inputs_hold g.place
  degree_bound_of_presentation_bound g.place g.good_reduction_has_model (frame_estimates_of_mass_le_one g.saturated_of_lift_base g.scheme_inputs_hold g.schemeData2 g.schemeComparison hSchemeHold) hMain
    (base_estimates_of_scheme_inputs g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower) (Scheme.local_multiplicity_data_holds g.scheme_inputs_hold g.saturated_of_lift_base) ex
    (frame_height_bounds_holds2 g.change g.place lo hMain ex) badPrime p b

theorem paired_bounds_of_geometric_inputs (k : Scheme.SchemeInputs) (w : SmoothCurveData.CurveBaseChangeProperties2) (p : ∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g)
    (s : hasBasicBound.logDifferentialDependence) (d : ChartDerivationReduction) : BaseChangeVolumeBound ∧ DegreeGapBoundOfLocalWeights :=
  have m := combine_jacobian_orbits_and_bounds (second_effective_companion k w) p (combine_wide_scale_and_polynomials (wide_scale_of_dependence s) d)
  ⟨HodgeIndexProperty.degree_difference_bound_base_change m, HodgeIndexProperty.degree_difference_bound m (baseChange_property k w)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory
