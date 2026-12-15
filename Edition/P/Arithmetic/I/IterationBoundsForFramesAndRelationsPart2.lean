/- Reading edition
Bounds algebraic dependence degrees, coordinate weights, theta frame parameters, depth
factors and unipotent relation sums by explicit iterates of a growth function.
-/

import P.Arithmetic.G.GrowthIterationBoundPredicates
import P.AbelianHeights.E.ExplicitComputableBoundFunctionsPart2
import P.Periods.E.ExplicitThetaFrameHeightParameters

namespace ArithmeticCore.Effective.TranscendenceBasisAlgSize

open ArithmeticCore.V.Vojta ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations ArithmeticCore.AbelianHeights2.CyclotomicSpecialization PeriodLatticeRealization

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : Good H)
include h

theorem dependence_degree_le_iterate (hx : x ≤ H^[n] b) :
    HeightConstants.algebraic_dependence_degree x ≤ H^[n + 12] b := by
  unfold HeightConstants.algebraic_dependence_degree
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem dependence_aux_le_iterate_18 (hx : x ≤ H^[n] b) :
    HeightConstants.relationMonomialCountBound x ≤ H^[n + 18] b := by
  unfold HeightConstants.relationMonomialCountBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply dependence_degree_le_iterate h
    | apply h.val_add_le | apply h.twice_pow_le

theorem dependence_aux_le_iterate_74 (hx : x ≤ H^[n] b) :
    HeightConstants.dependenceHeightBound x ≤ H^[n + 74] b := by
  unfold HeightConstants.dependenceHeightBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply dependence_degree_le_iterate h
    | apply dependence_aux_le_iterate_18 h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem dependence_composite_le_iterate_97 (hx : x ≤ H^[n] b) :
    HeightConstants.logHeightComparisonConstant x ≤ H^[n + 97] b := by
  unfold HeightConstants.logHeightComparisonConstant
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply dependence_aux_le_iterate_18 h | apply dependence_aux_le_iterate_74 h | apply h.val_add_le
    | apply h.val_prod_le_add

theorem frame_four_arg_le_iterate_12 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    HeightConstants.combinedSystemBound x y z u ≤ H^[n + 12] b := by
  unfold HeightConstants.combinedSystemBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem frame_unary_le_iterate_6 (hx : x ≤ H^[n] b) :
    triangularNumberSucc x ≤ H^[n + 6] b := by
  unfold triangularNumberSucc
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply eventually_div_le_add

theorem coord_weight_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    fourierCoefficientBound x y ≤ H^[n + 86] b := by
  unfold fourierCoefficientBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply frame_unary_le_iterate_6 h | apply h.val_add_le
    | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth

theorem theta_frame_exponent_le_iterate (hx : x ≤ H^[n] b) :
    thetaFrameExponent x ≤ H^[n + 9] b := by
  unfold thetaFrameExponent
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply eventually_div_le_add

theorem frame_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    thetaFrameHeightComparison x y z ≤ H^[n + 210] b := by
  unfold thetaFrameHeightComparison
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply dependence_composite_le_iterate_97 h
    | apply frame_four_arg_le_iterate_12 h | apply coord_weight_le_iterate h | apply theta_frame_exponent_le_iterate h | apply h.val_prod_le_add | apply h.twice_pow_le

theorem depth_aux_le_iterate_8 (hx : x ≤ H^[n] b) :
    reductionConstant x ≤ H^[n + 8] b := by
  unfold reductionConstant
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le | apply h.factorial_le_growth

theorem depth_aux_le_iterate_44 (hx : x ≤ H^[n] b) :
    thetaFrameLevelThreshold x ≤ H^[n + 44] b := by
  unfold thetaFrameLevelThreshold
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply depth_aux_le_iterate_8 h
    | apply frame_unary_le_iterate_6 h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth

theorem depth_binary_factor_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    heightBoundConstant2 x y ≤ H^[n + 63] b := by
  unfold heightBoundConstant2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply depth_aux_le_iterate_44 h
    | apply frame_unary_le_iterate_6 h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth

theorem depth_aux_le_iterate_5 (hx : x ≤ H^[n] b) :
    symmetricIndexCount x ≤ H^[n + 5] b := by
  unfold symmetricIndexCount
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply eventually_div_le_add

theorem depth_aux_le_iterate_26 (hx : x ≤ H^[n] b) :
    thetaErrorDenominator x ≤ H^[n + 26] b := by
  unfold thetaErrorDenominator
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply depth_aux_le_iterate_5 h | apply h.val_add_le
    | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth

theorem depth_binary_aux_le_iterate_43 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    thetaLevelThreshold x y ≤ H^[n + 43] b := by
  unfold thetaLevelThreshold
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply depth_aux_le_iterate_26 h | apply h.val_add_le
    | apply h.val_prod_le_add | apply h.twice_pow_le

theorem slope_unary_factor_le_iterate (hx : x ≤ H^[n] b) :
    reductionDenominatorBound x ≤ H^[n + 16] b := by
  unfold reductionDenominatorBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem dual_height_jump_le_iterate (hx : x ≤ H^[n] b) :
    dual_height_jump x ≤ H^[n + 63] b := by
  unfold dual_height_jump
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply depth_binary_aux_le_iterate_43 h
    | apply slope_unary_factor_le_iterate h | apply h.val_prod_le_add

theorem depth_modulus_factor_le_iterate (hx : x ≤ H^[n] b) :
    levelModulus2 x ≤ H^[n + 68] b := by
  unfold levelModulus2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply dual_height_jump_le_iterate h | apply h.val_add_le
    | apply h.val_prod_le_add

theorem depth_modulus_le_iterate (hx : x ≤ H^[n] b) :
    levelBoundGrowth x ≤ H^[n + 202] b := by
  unfold levelBoundGrowth
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply depth_modulus_factor_le_iterate h
    | apply dual_height_jump_le_iterate h | apply h.val_add_le | apply h.val_prod_le_add

theorem relation_slope_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    vanishingOrderSlopeBound x y ≤ H^[n + 49] b := by
  unfold vanishingOrderSlopeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply slope_unary_factor_le_iterate h | apply h.val_add_le
    | apply h.val_prod_le_add | apply h.twice_pow_le

theorem relation_binary_le_iterate_16 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    actionSignatureCount x y ≤ H^[n + 16] b := by
  unfold actionSignatureCount
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_prod_le_add | apply h.twice_pow_le
    | apply h.factorial_le_growth

theorem relation_unary_le_iterate_5 (hx : x ≤ H^[n] b) :
    normalizedDimensionGain x ≤ H^[n + 5] b := by
  unfold normalizedDimensionGain
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply eventually_div_le_add

theorem relation_five_arg_le_iterate_33 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (hWitness : v ≤ H^[n] b) :
    monomialCountBound3 x y z u v ≤ H^[n + 33] b := by
  unfold monomialCountBound3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_binary_le_iterate_16 h | apply relation_unary_le_iterate_5 h
    | apply h.val_prod_le_add | apply h.twice_pow_le

theorem relation_five_arg_le_iterate_38 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hWitness : v ≤ H^[n] b) :
    relationDegreeBound3 x y z u v ≤ H^[n + 38] b := by
  unfold relationDegreeBound3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_five_arg_le_iterate_33 h | apply h.val_prod_le_add
    | apply scheme_sub_le_sum_pair

theorem relation_seven_arg_le_iterate_152 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hWitness : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    coefficientHeightBound x y z u v w p ≤ H^[n + 152] b := by
  unfold coefficientHeightBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_unary_le_iterate_5 h
    | apply relation_five_arg_le_iterate_38 h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem relation_seven_arg_le_iterate_226 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hWitness : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    relationSizeBound2 x y z u v w p ≤ H^[n + 226] b := by
  unfold relationSizeBound2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_five_arg_le_iterate_33 h
    | apply relation_seven_arg_le_iterate_152 h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply scheme_sub_le_sum_pair

theorem relation_seven_arg_le_iterate_326 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (hWitness : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    radicalInstanceSize x y z u v w p ≤ H^[n + 326] b := by
  unfold radicalInstanceSize
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_five_arg_le_iterate_38 h
    | apply relation_unary_le_iterate_5 h | apply relation_seven_arg_le_iterate_226 h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem tower_unary_le_iterate_12 (hx : x ≤ H^[n] b) :
    determinantWeight x ≤ H^[n + 12] b := by
  unfold determinantWeight
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_unary_le_iterate_5 h | apply h.val_add_le
    | apply h.val_prod_le_add

theorem tower_unary_le_iterate_41 (hx : x ≤ H^[n] b) :
    determinantHeightConst x ≤ H^[n + 41] b := by
  unfold determinantHeightConst
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_unary_le_iterate_5 h | apply tower_unary_le_iterate_12 h
    | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth

theorem tower_unary_le_iterate_31 (hx : x ≤ H^[n] b) :
    determinantExponent x ≤ H^[n + 31] b := by
  unfold determinantExponent
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_unary_le_iterate_5 h | apply tower_unary_le_iterate_12 h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem tower_unary_le_iterate_16 (hx : x ≤ H^[n] b) :
    jacobianHeightConst x ≤ H^[n + 16] b := by
  unfold jacobianHeightConst
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_unary_le_iterate_5 h | apply h.val_add_le
    | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth

theorem relation_unary_le_iterate_12 (hx : x ≤ H^[n] b) :
    jacobianExponent x ≤ H^[n + 12] b := by
  unfold jacobianExponent
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply relation_unary_le_iterate_5 h | apply h.val_add_le
    | apply h.val_prod_le_add

theorem tower_budget_le_iterate {slope : ℕ → ℕ → ℕ} (hSlope2 : BinaryIterateBound H b 55 slope) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    cumulativeBound2 slope x y ≤ H^[n + 1656] b := by
  unfold cumulativeBound2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hSlope2 | apply relation_seven_arg_le_iterate_326 h
    | apply tower_unary_le_iterate_12 h | apply tower_unary_le_iterate_41 h | apply tower_unary_le_iterate_31 h | apply relation_unary_le_iterate_5 h | apply tower_unary_le_iterate_16 h
    | apply relation_unary_le_iterate_12 h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply max_le

theorem relation_tower_sum_le_iterate {slope : ℕ → ℕ → ℕ} (hSlope2 : BinaryIterateBound H b 52 slope) (hx : x ≤ H^[n] b) :
    cumulativeTowerBudget slope x ≤ H^[n + 4992] b := by
  unfold cumulativeTowerBudget
  refine val_sum_le_log_card h 3322 ?_ fun _ _ => val_sum_le_log_card h 1661 ?_ fun _ _ => ?_
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hSlope2
    | apply tower_budget_le_iterate h | apply h.val_add_le

end ArithmeticCore.Effective.TranscendenceBasisAlgSize
