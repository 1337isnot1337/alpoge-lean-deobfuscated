/- Reading edition
Tracks explicit growth iteration counts through cone height estimates, section bounds and
auxiliary arithmetic expressions to bound the final height error and depth index.
-/

import P.Arithmetic.I.IterationBoundsForSectionInputs

namespace ArithmeticCore.Effective.TranscendenceBasisAlgSize

open ArithmeticCore.V.Vojta ArithmeticCore.AbelianHeights2

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : Good H)
include h

theorem section_aux_power_le_iterate (hx : x ≤ H^[n] b) :
    homogenizationBound x ≤ H^[n + 16] b := by
  unfold homogenizationBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem double_degree_succ_prod_le_iterate (hx : x ≤ H^[n] b) :
    degreeProductBound x ≤ H^[n + 6] b := by
  unfold degreeProductBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem degree_prod_add_three_le_iterate (hx : x ≤ H^[n] b) :
    degreeShiftBound x ≤ H^[n + 11] b := by
  unfold degreeShiftBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply double_degree_succ_prod_le_iterate h
    | apply h.val_add_le

theorem shifted_square_sum_le_iterate (hx : x ≤ H^[n] b) :
    shiftedSquareBound x ≤ H^[n + 8] b := by
  unfold shiftedSquareBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem square_add_five_mul_le_iterate (hx : x ≤ H^[n] b) :
    quadraticLinearBound x ≤ H^[n + 6] b := by
  unfold quadraticLinearBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem cubic_succ_power_sum_le_iterate (hx : x ≤ H^[n] b) :
    archimedeanSizeBound x ≤ H^[n + 9] b := by
  unfold archimedeanSizeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem square_succ_power_add_one_le_iterate (hx : x ≤ H^[n] b) :
    innerPowerBound x ≤ H^[n + 8] b := by
  unfold innerPowerBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem cubic_scaled_power_le_iterate (hx : x ≤ H^[n] b) :
    cubicPowerBound x ≤ H^[n + 14] b := by
  unfold cubicPowerBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply square_succ_power_add_one_le_iterate h
    | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem cone_quadratic_product_le_iterate (hx : x ≤ H^[n] b) :
    discriminantGrowthBound x ≤ H^[n + 25] b := by
  unfold discriminantGrowthBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply cubic_scaled_power_le_iterate h
    | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem cone_height_natValue_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (hWitness : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) (hq : q ≤ H^[n] b) (hr : r ≤ H^[n] b) (hs : s ≤ H^[n] b)
    (ht : t ≤ H^[n] b) :
    ConeHeightBounds.natValue x y z u v w p q r s t ≤ H^[n + 59] b := by
  unfold ConeHeightBounds.natValue
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem bound_le_iterate_add {FP : ℕ → ℕ} (hFPBound : UnaryIterateBound H b 14 FP) {boundFn7 : ℕ → ℕ} (hGenBound5 : UnaryIterateBound H b 11 boundFn7) {partitionValue : ℕ → ℕ}
    (hPartBound : UnaryIterateBound H b 9 partitionValue) {boundSeq : ℕ → ℕ} (hCurveBound : UnaryIterateBound H b 12 boundSeq) {TranscendenceData : ℕ → ℕ} (hFactorBound9 : UnaryIterateBound H b 28 TranscendenceData)
    (hx : x ≤ H^[n] b) :
    ConeHeightBounds.bound FP boundFn7 partitionValue boundSeq TranscendenceData x ≤ H^[n + 146] b := by
  unfold ConeHeightBounds.bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hFPBound | apply hGenBound5 | apply hPartBound
    | apply hCurveBound | apply hFactorBound9 | apply cone_height_natValue_le_iterate h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem twice_succ_product_le_iterate (hx : x ≤ H^[n] b) :
    integralityBound2 x ≤ H^[n + 6] b := by
  unfold integralityBound2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem linear_quartic_sum_le_iterate (hx : x ≤ H^[n] b) :
    minpolyHeightBound x ≤ H^[n + 14] b := by
  unfold minpolyHeightBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem combined_unary_bound_le_iterate_48 {F : ℕ → ℕ} (hF : UnaryIterateBound H b 9 F) {F' : ℕ → ℕ} (hF' : UnaryIterateBound H b 17 F')
    (hx : x ≤ H^[n] b) :
    combinedHeightBound3 F F' x ≤ H^[n + 48] b := by
  unfold combinedHeightBound3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hF | apply hF' | apply h.val_add_le
    | apply h.val_prod_le_add

theorem succ_pow_double_le_iterate (hx : x ≤ H^[n] b) :
    squaredPowerBound x ≤ H^[n + 6] b := by
  unfold squaredPowerBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem succ_power_quadratic_le_iterate (hx : x ≤ H^[n] b) :
    powerQuadraticBound x ≤ H^[n + 13] b := by
  unfold powerQuadraticBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply succ_pow_double_le_iterate h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem scaled_quadratic_sum_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coefficientLinearBound x y ≤ H^[n + 15] b := by
  unfold coefficientLinearBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem power_quadratic_sum_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    chartSumBound x y ≤ H^[n + 33] b := by
  unfold chartSumBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply succ_power_quadratic_le_iterate h | apply scaled_quadratic_sum_le_iterate h | apply h.val_add_le

theorem scaled_power_sum_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    chartScaledBound x y ≤ H^[n + 41] b := by
  unfold chartScaledBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply power_quadratic_sum_le_iterate h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem pair_factorial_power_le_iterate (hx : x ≤ H^[n] b) :
    factorialPowerBound3 x ≤ H^[n + 7] b := by
  unfold factorialPowerBound3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_prod_le_add | apply h.twice_pow_le
    | apply h.factorial_le_growth | apply scheme_sub_le_sum_pair | apply eventually_div_le_add

theorem double_add_succ_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    rankShift x y ≤ H^[n + 6] b := by
  unfold rankShift
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem scaled_square_linear_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    primeScaledBound x y z ≤ H^[n + 13] b := by
  unfold primeScaledBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply double_add_succ_le_iterate h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem succ_scaled_square_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    firstLiftBound x y z ≤ H^[n + 19] b := by
  unfold firstLiftBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply scaled_square_linear_le_iterate h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem power_scaled_square_sum_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    secondLiftBound x y z ≤ H^[n + 30] b := by
  unfold secondLiftBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply succ_scaled_square_le_iterate h
    | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem scaled_ternary_sum_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    thirdLiftBound x y z ≤ H^[n + 43] b := by
  unfold thirdLiftBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply power_scaled_square_sum_le_iterate h
    | apply double_add_succ_le_iterate h | apply h.val_add_le | apply h.val_prod_le_add

theorem four_arg_bound_le_iterate_87 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    baseLiftBound x y z u ≤ H^[n + 87] b := by
  unfold baseLiftBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply scaled_ternary_sum_le_iterate h
    | apply power_scaled_square_sum_le_iterate h | apply double_add_succ_le_iterate h | apply h.val_add_le | apply h.val_prod_le_add

theorem five_arg_bound_le_iterate_178 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hWitness : v ≤ H^[n] b) :
    totalLiftBound x y z u v ≤ H^[n + 178] b := by
  unfold totalLiftBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply double_add_succ_le_iterate h
    | apply scaled_square_linear_le_iterate h | apply succ_scaled_square_le_iterate h | apply scaled_ternary_sum_le_iterate h
    | apply four_arg_bound_le_iterate_87 h | apply h.val_add_le | apply h.val_prod_le_add

theorem degree_factorial_sum_le_iterate (hx : x ≤ H^[n] b) :
    factorialSumBound x ≤ H^[n + 24] b := by
  unfold factorialSumBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply double_degree_succ_prod_le_iterate h
    | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.factorial_le_growth | apply scheme_sub_le_sum_pair | apply eventually_div_le_add

theorem unary_size_le_iterate_7 (hx : x ≤ H^[n] b) :
    tripleSquareBound x ≤ H^[n + 7] b := by
  unfold tripleSquareBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem unary_size_le_iterate_9 (hx : x ≤ H^[n] b) :
    degreeBound31 x ≤ H^[n + 9] b := by
  unfold degreeBound31
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le | apply h.factorial_le_growth

theorem unary_size_le_iterate_41 (hx : x ≤ H^[n] b) :
    heightConstant5 x ≤ H^[n + 41] b := by
  unfold heightConstant5
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply unary_size_le_iterate_9 h
    | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem unary_composite_le_iterate_27 {F : ℕ → ℕ} (hF : UnaryIterateBound H b 17 F) (hx : x ≤ H^[n] b) :
    chartCoefficientBound F x ≤ H^[n + 27] b := by
  unfold chartCoefficientBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hF | apply h.val_add_le
    | apply h.val_prod_le_add

theorem pair_size_le_iterate_29 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    pairPolynomialBound (x, y) ≤ H^[n + 29] b := by
  unfold pairPolynomialBound
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem auxiliary_composite_le_iterate_30 {FC : ℕ → ℕ} (hFCBound : UnaryIterateBound H b 17 FC) (hx : x ≤ H^[n] b) :
    fourierCoefficientBound2 FC x ≤ H^[n + 30] b := by
  unfold fourierCoefficientBound2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hFCBound | apply h.val_add_le
    | apply h.val_prod_le_add

theorem binary_size_le_iterate_15 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    linearOffsetBound x y ≤ H^[n + 15] b := by
  unfold linearOffsetBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem max_composite_le_iterate_284 {F : ℕ → ℕ} (hF : UnaryIterateBound H b 281 F) (hx : x ≤ H^[n] b) :
    maxWithSelf F x ≤ H^[n + 284] b := by
  unfold maxWithSelf
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hF | apply max_le

theorem combined_ternary_bound_le_iterate_1677 {homogenized : ℕ → ℕ} (hHomogenizedBound : UnaryIterateBound H b 19 homogenized) {F₁ : ℕ → ℕ} (hF₁ : UnaryIterateBound H b 149 F₁)
    {F₂ : ℕ → ℕ} (hF₂ : UnaryIterateBound H b 51 F₂) {F₃ : ℕ → ℕ} (hGraded2 : UnaryIterateBound H b 58 F₃) {c₀ : ℕ → ℕ}
    (hc₀ : UnaryIterateBound H b 10 c₀) {F₄ : ℕ → ℕ} (hFour6 : UnaryIterateBound H b 278 F₄) {fAux : ℕ → ℕ} (hNondegF2 : UnaryIterateBound H b 30 fAux)
    {gAux : ℕ → ℕ} (hgAux9 : UnaryIterateBound H b 46 gAux) {fSecondary : ℕ → ℕ → ℕ} (hfSecondary : BinaryIterateBound H b 33 fSecondary) {gBound : ℕ → ℕ → ℕ}
    (hgBound2 : BinaryIterateBound H b 18 gBound) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    assembledHeightBound homogenized F₁ F₂ F₃ c₀ F₄ fAux gAux fSecondary gBound x y z ≤ H^[n + 1677] b := by
  unfold assembledHeightBound
  dsimp only
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hHomogenizedBound
    | apply hF₁ | apply hF₂ | apply hGraded2 | apply hc₀ | apply hFour6 | apply hNondegF2 | apply hgAux9 | apply hfSecondary | apply hgBound2
    | apply max_composite_le_iterate_284 h | apply h.val_add_le | apply h.val_prod_le_add | apply max_le

theorem section_four_arg_le_iterate_1680 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    coneHeightConstant x y z u ≤ H^[n + 1680] b := by
  unfold coneHeightConstant
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply combined_ternary_bound_le_iterate_1677 h
    | apply section_aux_power_le_iterate h | apply bound_le_iterate_add h | apply degree_prod_add_three_le_iterate h
    | apply shifted_square_sum_le_iterate h | apply square_add_five_mul_le_iterate h
    | apply cubic_succ_power_sum_le_iterate h | apply cone_quadratic_product_le_iterate h
    | apply combined_unary_bound_le_iterate_48 h | apply twice_succ_product_le_iterate h
    | apply linear_quartic_sum_le_iterate h | apply scaled_power_sum_le_iterate h | apply pair_factorial_power_le_iterate h
    | apply five_arg_bound_le_iterate_178 h | apply degree_factorial_sum_le_iterate h | apply unary_size_le_iterate_7 h
    | apply unary_size_le_iterate_41 h | apply unary_composite_le_iterate_27 h | apply pair_size_le_iterate_29 h
    | apply auxiliary_composite_le_iterate_30 h | apply binary_size_le_iterate_15 h

theorem section_assembly_le_iterate_3107 {J₀ : ℕ → ℕ → ℕ} (hJ₀ : BinaryIterateBound H b 1182 J₀) {F : ℕ → ℕ → ℕ → ℕ} (hF : TernaryIterateBound H b 143 F)
    {a' : ℕ → ℕ → ℕ} (ha' : BinaryIterateBound H b 39 a') {p₀ : ℕ → ℕ → ℕ} (hp₀ : BinaryIterateBound H b 3 p₀) {a₁ : ℕ → ℕ}
    (ha₁ : UnaryIterateBound H b 5 a₁) {costFn : ℕ → ℕ → ℕ → ℕ → ℕ} (hLocalApproxBound : QuaternaryIterateBound H b 1683 costFn) {degreeFn2 : ℕ → ℕ}
    (hFc : UnaryIterateBound H b 19 degreeFn2) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    coneHeightOffset J₀ F a' p₀ a₁ costFn degreeFn2 x y z ≤ H^[n + 3107] b := by
  unfold coneHeightOffset
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hJ₀ | apply hF | apply ha'
    | apply hp₀ | apply ha₁ | apply hLocalApproxBound | apply hFc | apply h.val_add_le | apply h.val_prod_le_add

theorem section_bound_le_iterate_3110 {B : ℕ → ℕ} (hB : UnaryIterateBound H b 4 B) {G : ℕ → ℕ} (hG : UnaryIterateBound H b 4 G) {G₁ : ℕ → ℕ}
    (hG₁ : UnaryIterateBound H b 4 G₁) {G₂ : ℕ → ℕ} (hG₂ : UnaryIterateBound H b 4 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b)
    (hz : z ≤ H^[n] b) :
    effectiveBound B G G₁ G₂ x y z ≤ H^[n + 3110] b := by
  unfold effectiveBound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hB
    | apply hG | apply hG₁ | apply hG₂ | apply section_assembly_le_iterate_3107 h | apply section_binary_input_le_iterate h
    | apply section_ternary_input_le_iterate h | apply section_binary_input_le_iterate_36 h | apply section_four_arg_le_iterate_1680 h
    | apply section_aux_power_le_iterate h | apply h.val_add_le | apply h.val_prod_le_add

theorem scaled_section_bound_le_iterate {G : ℕ → ℕ} (hG : UnaryIterateBound H b 7 G) {F : ℕ → ℕ} (hF : UnaryIterateBound H b 8 F) {C : ℕ → ℕ → ℕ → ℕ}
    (hC : TernaryIterateBound H b 3113 C) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    abelianHeightConstant G F C x y z u ≤ H^[n + 3154] b := by
  unfold abelianHeightConstant
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hG | apply hF | apply hC
    | apply h.val_add_le | apply h.val_prod_le_add

theorem binary_size_le_iterate_7 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    rationalIndex x y ≤ H^[n + 7] b := by
  unfold rationalIndex
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply scheme_sub_le_sum_pair

theorem binary_size_le_iterate_9 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    diagonalIndex x y ≤ H^[n + 9] b := by
  unfold diagonalIndex
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply scheme_sub_le_sum_pair

theorem height_error_core_le_iterate {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : QuaternaryIterateBound H b 218 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hCEightSpec : QuaternaryIterateBound H b 3160 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    combinedConstant2 C₁ C₈ x y z u ≤ H^[n + 3400] b := by
  unfold combinedConstant2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hC₁ | apply hCEightSpec
    | apply binary_size_le_iterate_7 h | apply binary_size_le_iterate_9 h | apply h.val_add_le | apply h.val_prod_le_add

theorem height_error_by_genus_le_iterate {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : QuaternaryIterateBound H b 215 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hCEightSpec : QuaternaryIterateBound H b 3157 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    genusAdjustedConstant C₁ C₈ x y z u ≤ H^[n + 6803] b := by
  unfold genusAdjustedConstant
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hC₁
    | apply hCEightSpec | apply height_error_core_le_iterate h

theorem depth_index_core_le_iterate {M₁ : ℕ → ℕ → ℕ} (hM₁ : BinaryIterateBound H b 71 M₁) {M₂ : ℕ → ℕ} (hM₂ : UnaryIterateBound H b 6 M₂)
    {modulus3 : ℕ → ℕ} (hModPos : UnaryIterateBound H b 208 modulus3) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    combinedLevel4 M₁ M₂ modulus3 x y ≤ H^[n + 299] b := by
  unfold combinedLevel4
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hM₁ | apply hM₂ | apply hModPos | apply binary_size_le_iterate_9 h | apply h.val_prod_le_add

theorem depth_index_by_genus_le_iterate {M₁ : ℕ → ℕ → ℕ} (hM₁ : BinaryIterateBound H b 68 M₁) {M₂ : ℕ → ℕ} (hM₂ : UnaryIterateBound H b 3 M₂) {modulus3 : ℕ → ℕ}
    (hModPos : UnaryIterateBound H b 205 modulus3) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    genusAdjustedLevel M₁ M₂ modulus3 x y ≤ H^[n + 601] b := by
  unfold genusAdjustedLevel
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hM₁
    | apply hM₂ | apply hModPos | apply depth_index_core_le_iterate h

end ArithmeticCore.Effective.TranscendenceBasisAlgSize
