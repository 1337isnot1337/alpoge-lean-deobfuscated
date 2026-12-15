/- Reading edition
Combines the rational place facts, valuation box estimates and chart derivation reduction
with the core volume argument to derive the final height inequality from its arithmetic
hypothesis.
-/

import P.SurfaceInequalities.C.CoreVolumeBoundAssembly
import P.SurfaceInequalities.R.RationalPlacesFactsAssemblyPart2
import P.SurfaceInequalities.C.CurveFactsFromPlaceFacts
import P.SurfaceInequalities.C.CoreBoundsFullAssembly
import P.SurfaceInequalities.C.CoreAssemblyChain
import P.SurfaceInequalities.M.MainImplicationsStatement

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem final_bound_of_chart_reduction (c : ValuedFunctionFields.FunctionFieldInputs) (v : Val.BoxEstimates) (d : ChartDerivationReduction) : ExistsUniformFrameBound → UniformWeightedVolumeBound :=
  have p := place_properties
  have m := curve_facts_of_place_facts p
  have k := core_bounds_from_inputs c p v v.normalization3 m.pole
  have r := galois_action_facts_holds c p
  final_height_inequality p (small_cover_polynomials_hold (split_rectangle_bound_holds p m.split (tangent_frame_field_reduction_proof d)) m.vanishing_of_vanishing_on_generators m.coords) k.form
    (core_volume_bound_holds p m k.form (branch_data_of_place_facts p) (entropy_to_obstruction_reduction_holds p k (valuation_bound_assembly_holds c k.eq)) (rescaled_spread_bound_of_gain p m (uniform_spread_gain_holds p v k.form
      (spread_assembly_holds v m.pole (reduction_from_root_bound p v (restricted_stabilizer_holds v)) (weight_normalized_restriction_bound v k.form) (fixed_generator_facts_holds p r))
      (good_generator_growth_of_inputs p k.form (extension_valuation_bound_of_box_estimates v) (sector_bound_holds v (restricted_stabilizer_holds v)) (wronskian_criterion_holds v) (valuation_bound_of_box_estimates v))
      (basis_refinement_of_inputs v r k.form (unipotent_change_preserves_holds v)))) (weight_function_budget_holds p (weighted_finite_place_sum_bound p)))

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
