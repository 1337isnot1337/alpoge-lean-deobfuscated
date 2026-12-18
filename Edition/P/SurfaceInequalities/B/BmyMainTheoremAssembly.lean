/- Reading edition
Combines imported geometric inputs and local drop estimates to derive degree difference
bounds over number fields, local weight bounds, and explicit rational genus three curve
examples with prescribed local behaviour.
-/

import P.SurfaceInequalities.M.MainAssemblyOfHeightResults
import P.SurfaceInequalities.B.BoxEstimatesAndFrameHeightBounds
import P.SurfaceInequalities.H.HyperellipticReductionAssembly
import P.SurfaceInequalities.R.RationalCurveLocalInvariantWitness

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Inputs

theorem degree_difference_bound_base_change : BaseChangeVolumeBound := (paired_bounds_of_geometric_inputs scheme_inputs_hold change hLocalNames hasBasicBound.log_differential_dependence chart_derivation_reduction2).1

theorem degree_difference_bound : DegreeGapBoundOfLocalWeights := (paired_bounds_of_geometric_inputs scheme_inputs_hold change hLocalNames hasBasicBound.log_differential_dependence chart_derivation_reduction2).2

theorem degree_difference_discriminant_bound : DegreeGapLocalWeightBound := IsAdmissible8.degree_difference_discriminant_bound reduction_index_support_vanishing degree_difference_bound

theorem local_weight_bounds2 : LocalSpreadWeightBounds := IsAdmissible8.local_weight_bounds2

theorem global_bound_of_local_drop : GlobalBoundOfLocalDrop := wide_scale_of_dependence hasBasicBound.log_differential_dependence

theorem rational_curve_bad_reduction_example : ExistsHalfMassBadReductionCurve :=
  CurveData2.done (second_effective_companion scheme_inputs_hold change) point_bound_inputs.compat11 final_consequence.1 final_consequence.2.1 final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2

theorem rational_curve_local_bound_witness : RationalCurveLocalBoundWitness := CurveData2.rational_curve_local_bound_witness_of_half_mass local_weight_bounds2 rational_curve_bad_reduction_example

end ArithmeticCore.BogomolovMiyaokaYauTheory
