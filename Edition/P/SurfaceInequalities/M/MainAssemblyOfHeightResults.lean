/- Reading edition
Combines previously established imported steps to derive the height inequality, degree
bound statements, model existence examples, good reduction models, reduction index
support, and the final effective estimate.
-/

import P.SurfaceInequalities.O.OneNodeBadReductionAssembly
import P.SurfaceInequalities.G.GoodReductionAtAlmostAllPlaces
import P.SurfaceInequalities.C.ChartDerivationAndSchemeInputs
import P.SurfaceInequalities.C.CurveEstimateAndOrbitAssembly

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Inputs

theorem first_height_result : UniformCurveHeightEstimate := (cases_of_input_bound scheme_inputs_hold change hLocalNames hasBasicBound.log_differential_dependence chart_derivation_reduction2).1

theorem second_height_result : DegreeDifferenceLocalWeightBound := (cases_of_input_bound scheme_inputs_hold change hLocalNames hasBasicBound.log_differential_dependence chart_derivation_reduction2).2

theorem degree_bounds_nonempty_bdd_below : DegreeBoundsNonemptyAndBoundedBelow := baseChange_property scheme_inputs_hold change

theorem exists_model_one_not_zero : ExistsModelAtOneNotZero := EquivariantFiltrationPair.done final_consequence.1 final_consequence.2.1 final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2

theorem exists_one_singular_model_example : ExistsOneNodeBadReductionCurve :=
  errorSubspace.done (second_effective_companion scheme_inputs_hold change) point_bound_inputs.compat11 final_consequence.1 final_consequence.2.1 final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2

theorem good_reduction_has_model : Scheme.GoodReductionHasModel := (Scheme.rounding_balance_identity scheme_inputs_hold point_bound_inputs.saturated_of_lift_base).good_reduction_has_model

theorem reduction_index_support_vanishing : ReductionIndexSupportAndVanishing := IsAdmissible8.reduction_index_support_vanishing final_consequence.1 Scheme.dvr_finite_residue good_reduction_has_model

theorem exact : IsAdmissibleZeta := IsAdmissible8.exact reduction_index_support_vanishing second_height_result

theorem differentialFormCriterion_holds : DifferentialFormCriterion := sheaf_bound_of_dependence hasBasicBound.log_differential_dependence

end ArithmeticCore.BogomolovMiyaokaYauTheory
