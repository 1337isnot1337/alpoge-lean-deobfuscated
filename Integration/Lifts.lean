import P.M78262
import P.M62188
import P.M40786
import P.M30647
import P.M82248
import P.M27786
import P.M44186
import P.M89353
import P.M11478
import P.M29131
import P.M43316
import P.M97183
import P.M50245
import P.M76008
import P.M93734
import P.M98555
import P.M40101
import P.M02440
import P.M93595
import P.M42538
import P.M70643
import P.M12213
import P.M94300
import P.M14952
import P.M43721
import P.M48471
import P.M80285
import P.M71466
import P.M16024
import P.M23321
import P.M17545
import P.M10175
import P.M01995
import P.M50694
import P.M46881
import P.M09101
import P.M01936
import P.M71915
import P.M41983
import P.M79209
import P.M56764
import P.M54950
import RationalAbc.Lifts.HalfScaleDistance
import P.M46390
import P.M40305
import P.M87242
import P.M22820
import P.M91840
import P.M93263
import P.M32704
import P.M75567
import P.M74233
import P.M55760
import P.M52037
import P.M27142
import P.M97899
import P.M19989
import P.M90697
import P.M92557
import P.M28597

/-!
# Assembling lifts over a range of primes

Project 11, P.M98521. For each admissible finite set of separated scales,
the goal is to construct compatible data for primes between J^10 and 2J^10,
then obtain lifts with bounds on their size and error. See P.M54950, lines
17–19, and P.M40786, line 45 onward, for the precise quantifiers.

There are two inductions. First, at a small size, the approximation indexed
by (k, j) starts at (0, j). The cases (k, j) and (k, j + 1) give (k + 1, j + 1).
The diagonal k = j yields the needed approximation. Second, extend the range
of sizes up to 2J. The last application below passes the inputs to these two
inductions in the order of P.M54950, lines 161–167.
-/

namespace RationalAbcReading.Original

-- Local aliases preserve the terms and types of the original imports.
open w439130.E.w999802 renaming
  w922211 → IndependentSumSplit,
  w544833 → IndependentExtension,
  w826989 → PrimeParameterBounds,
  w794693 → ScaleBounds,
  w561869 → PreTransformBounds,
  w548929 → BoxAverageEstimate,
  w282232 → EnergyStep,
  w436789 → ApproximateFixedPoint,
  w950349 → RationalApproximation,
  w189056 → InitialColumn,
  w578497 → IteratedPreEstimate,
  w893764 → SuccessorColumn,
  w625417 → DiagonalApproximation,
  w919462 → split_independent_sum,
  w200545 → extend_independence,
  w178210 → prime_parameter_bounds,
  w303729 → scale_bounds,
  w369580 → pre_bounds_of_addition,
  w247105 → pre_addition,
  w156080 → box_average_estimate,
  w047168 → coordinate_average,
  w856468 → extract_constant_term,
  w203391 → line_average_distance,
  w374683 → shifted_box_estimate,
  w269987 → energy_step,
  w907149 → choose_samples,
  w486195 → find_approximate_fixed_point,
  w206512 → initialize_box,
  w674548 → rational_approximation,
  w069233 → evaluate_independent_input,
  w631877 → initial_column,
  w457061 → initial_box_comparison,
  w261461 → choose_model,
  w866538 → compare_model_to_reference,
  w515211 → compare_approximation_to_model,
  w010753 → diagonal_identity,
  w446698 → iterate_pre,
  w300958 → single_pre_step,
  w657601 → preserve_relation_under_pre,
  w524953 → commute_pre_and_scaling,
  w274627 → successor_column,
  w253893 → combine_adjacent_models,
  w368183 → preserve_distance_under_projection,
  w277482 → choose_fourth_term,
  w674525 → control_fourth_term,
  w807624 → choose_intermediate_model,
  w659575 → transfer_model_error,
  w622275 → scaled_model_estimates,
  w337807 → compare_scaled_model,
  w391594 → approximation_on_diagonal,
  w599500 → compare_scales

open w439130.E.w969710 renaming
  w734085 → LiftFamily,
  w554582 → assemble_lifts,
  w108575 → choose_test_family,
  w164158 → tail_distance,
  v094498 → line_estimates,
  w154976 → adjacent_level_order,
  w621397 → numerical_error_bound,
  w944051 → parameters_at_each_prime,
  w761960 → approximate_weighted_points,
  w268401 → reduction_distance,
  w144272 → control_sum_defect,
  w935276 → two_point_identities,
  w440293 → normalized_average_distance,
  w572136 → approximate_weighted_sum,
  w919686 → approximate_fibre,
  w025518 → extend_to_larger_size,
  w354107 → small_size_lifts,
  w908942 → induct_on_size,
  w199827 → conclude_lift_family

-- Project 11 · P.M54950 · lines 47–48
-- Specialize the metric bound to the filtration space. The two instances
-- come from P.M44585, lines 17–32, with precisely the same zero and action.
theorem half_scale_distance : w439130.E.w969710.w753329 := by
  intro p _ _ V x y e c hd hc hx
  letI : Lifts.HadamardSpace V.M.F := ⟨w357961.v767560.w323410⟩
  letI : Lifts.MetricCone V.M.F :=
    ⟨w357961.w903466.zero_smul', w357961.w903466.w889043, w357961.w903466.w373261⟩
  exact Lifts.half_scale_distance x y e c hd hc hx

-- Project 11 · P.M98521 · lines 65–84
theorem provide_lifts : LiftFamily := by
  -- P.M74285, lines 8–9 and 105–107. Separate one term from a finite sum
  -- and arrange independence while fixing the given coordinates.
  have splitSum : IndependentSumSplit := split_independent_sum
  have extendIndep : IndependentExtension := extend_independence
  have primeBounds : PrimeParameterBounds := prime_parameter_bounds
  have scales : ScaleBounds := scale_bounds
  have preBounds : PreTransformBounds := pre_bounds_of_addition pre_addition

  -- P.M78262, lines 63–76. The step decreases a squared size, up to a
  -- controlled error, and bounds the displacement of a box action.
  have average : BoxAverageEstimate :=
    box_average_estimate (coordinate_average splitSum extract_constant_term line_average_distance)
      shifted_box_estimate
  have decrease : EnergyStep := energy_step choose_samples primeBounds scales average
  have fixedPoint : ApproximateFixedPoint :=
    find_approximate_fixed_point primeBounds scales initialize_box decrease
  have approximate : RationalApproximation :=
    rational_approximation primeBounds scales extendIndep (evaluate_independent_input extendIndep)

  -- P.M78262, lines 101–112. Assemble the initial column, the step from
  -- adjacent levels, and the extraction of a rational approximation on the diagonal.
  have initial : InitialColumn :=
    initial_column primeBounds scales fixedPoint (initial_box_comparison splitSum) choose_model
      approximate compare_model_to_reference compare_approximation_to_model diagonal_identity
  have iterated : IteratedPreEstimate :=
    iterate_pre single_pre_step preBounds (preserve_relation_under_pre pre_addition preBounds)
      commute_pre_and_scaling
  have advance : SuccessorColumn :=
    successor_column primeBounds scales
      (combine_adjacent_models primeBounds scales extendIndep preserve_distance_under_projection)
      approximate choose_fourth_term control_fourth_term choose_intermediate_model iterated
      transfer_model_error (scaled_model_estimates extendIndep) choose_model
      compare_approximation_to_model compare_scaled_model
  have diagonal : DiagonalApproximation := approximation_on_diagonal primeBounds scales compare_scales

  -- P.M54950, lines 150–167. The estimates for weighted sums give the step
  -- between sizes. The small-size statement provides the base of the induction.
  exact @assemble_lifts primeBounds initial advance diagonal
    half_scale_distance choose_test_family tail_distance line_estimates adjacent_level_order
    numerical_error_bound parameters_at_each_prime approximate_weighted_points reduction_distance
    control_sum_defect two_point_identities normalized_average_distance approximate_weighted_sum
    approximate_fibre extend_to_larger_size small_size_lifts induct_on_size conclude_lift_family

end RationalAbcReading.Original
