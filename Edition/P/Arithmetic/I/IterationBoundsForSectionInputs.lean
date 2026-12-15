/- Reading edition
Derives growth iteration bounds for polynomial box sizes and auxiliary functions that
combine to form the binary and ternary inputs to section estimates.
-/

import P.Arithmetic.G.GrowthIterationBoundPredicates
import P.AbelianHeights.C.ComputableEffectiveHeightBounds

namespace ArithmeticCore.Effective.TranscendenceBasisAlgSize

open ArithmeticCore.V.Vojta ArithmeticCore.AbelianHeights2

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : Good H)
include h

theorem succ_pow_self_le_iterate (hx : x ≤ H^[n] b) :
    exponentialBound2 x ≤ H^[n + 5] b := by
  unfold exponentialBound2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.twice_pow_le

theorem growth_composite_le_iterate_18 {G : ℕ → ℕ} (hG : UnaryIterateBound H b 13 G) (hx : x ≤ H^[n] b) :
    shiftedDegreeBound G x ≤ H^[n + 18] b := by
  unfold shiftedDegreeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hG | apply h.val_add_le
    | apply h.val_prod_le_add

theorem boxPolynomialSizeBound_le_iterate (hx : x ≤ H^[n] b) :
    twoPowAddTwice x ≤ H^[n + 6] b := by
  unfold twoPowAddTwice
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem section_unary_le_iterate_7 (hx : x ≤ H^[n] b) :
    quadSizeBound x ≤ H^[n + 7] b := by
  unfold quadSizeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem three_function_bound_le_iterate_145 {G₁ : ℕ → ℕ} (hG₁ : UnaryIterateBound H b 10 G₁) {G₂ : ℕ → ℕ} (hG₂ : UnaryIterateBound H b 10 G₂) {T : ℕ → ℕ}
    (hT : UnaryIterateBound H b 21 T) (hx : x ≤ H^[n] b) :
    localCotangentSizeBound G₁ G₂ T x ≤ H^[n + 145] b := by
  unfold localCotangentSizeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hG₁ | apply hG₂ | apply hT
    | apply boxPolynomialSizeBound_le_iterate h | apply section_unary_le_iterate_7 h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem section_unary_le_iterate_6 (hx : x ≤ H^[n] b) :
    reductionDegreeBound x ≤ H^[n + 6] b := by
  unfold reductionDegreeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
    | apply h.twice_pow_le

theorem section_binary_le_iterate_12 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    reducedPolynomialDegreeBound x y ≤ H^[n + 12] b := by
  unfold reducedPolynomialDegreeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply section_unary_le_iterate_6 h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem binary_of_unary_le_iterate_39 {T : ℕ → ℕ} (hT : UnaryIterateBound H b 21 T) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    wittDeltaExponentBound T x y ≤ H^[n + 39] b := by
  unfold wittDeltaExponentBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hT
    | apply section_binary_le_iterate_12 h | apply h.val_add_le | apply h.val_prod_le_add

theorem growth_composite_le_iterate_34 {G : ℕ → ℕ} (hG : UnaryIterateBound H b 13 G) (hx : x ≤ H^[n] b) :
    combinedSizeBound G x ≤ H^[n + 34] b := by
  unfold combinedSizeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hG | apply h.val_add_le
    | apply h.val_prod_le_add

theorem section_binary_le_iterate_29 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    reductionMultiplierDegreeBound x y ≤ H^[n + 29] b := by
  unfold reductionMultiplierDegreeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply section_unary_le_iterate_6 h
    | apply section_binary_le_iterate_12 h | apply h.val_add_le | apply h.val_prod_le_add

theorem binary_of_two_unaries_le_iterate_109 {T : ℕ → ℕ} (hT : UnaryIterateBound H b 21 T) {C : ℕ → ℕ} (hC : UnaryIterateBound H b 37 C)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    wittMultiplierWeightBound T C x y ≤ H^[n + 109] b := by
  unfold wittMultiplierWeightBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hT | apply hC
    | apply section_binary_le_iterate_29 h | apply section_binary_le_iterate_12 h | apply h.val_add_le | apply h.val_prod_le_add

theorem auxiliary_unary_le_iterate_6 (hx : x ≤ H^[n] b) :
    baseWeightBound2 x ≤ H^[n + 6] b := by
  unfold baseWeightBound2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem auxiliary_unary_le_iterate_19 (hx : x ≤ H^[n] b) :
    weightedSumBound x ≤ H^[n + 19] b := by
  unfold weightedSumBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply auxiliary_unary_le_iterate_6 h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem section_binary_le_iterate_27 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    affineWeightBound x y ≤ H^[n + 27] b := by
  unfold affineWeightBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply auxiliary_unary_le_iterate_19 h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem unary_of_two_binaries_le_iterate_180 {T : ℕ → ℕ → ℕ} (hT : BinaryIterateBound H b 51 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : BinaryIterateBound H b 121 k₁)
    (hx : x ≤ H^[n] b) :
    wittElimSizeBound T k₁ x ≤ H^[n + 180] b := by
  unfold wittElimSizeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hT | apply hk₁ | apply h.val_add_le

theorem combined_binary_le_iterate_215 {C₀ : ℕ → ℕ} (hC₀ : UnaryIterateBound H b 28 C₀) {T : ℕ → ℕ → ℕ} (hT : BinaryIterateBound H b 48 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : BinaryIterateBound H b 118 k₁) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    wittDegreeBound C₀ T k₁ x y ≤ H^[n + 215] b := by
  unfold wittDegreeBound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hC₀
    | apply hT | apply hk₁ | apply unary_of_two_binaries_le_iterate_180 h | apply h.val_add_le | apply h.val_prod_le_add

theorem six_function_bound_le_iterate_846 {T : ℕ → ℕ → ℕ} (hT : BinaryIterateBound H b 45 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : BinaryIterateBound H b 115 k₁)
    {p₀ : ℕ → ℕ → ℕ} (hp₀ : BinaryIterateBound H b 6 p₀) {C₀ : ℕ → ℕ} (hC₀ : UnaryIterateBound H b 25 C₀) {p₁ : ℕ → ℕ}
    (hp₁ : UnaryIterateBound H b 6 p₁) {k' : ℕ → ℕ → ℕ} (hk' : BinaryIterateBound H b 33 k') (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    wittPrimeThreshold T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 846] b := by
  unfold wittPrimeThreshold
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hT
    | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply unary_of_two_binaries_le_iterate_180 h
    | apply combined_binary_le_iterate_215 h | apply h.val_add_le | apply h.val_prod_le_add

theorem seven_function_bound_le_iterate_865 {B : ℕ → ℕ} (hB : UnaryIterateBound H b 13 B) {T : ℕ → ℕ → ℕ} (hT : BinaryIterateBound H b 42 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : BinaryIterateBound H b 112 k₁) {p₀ : ℕ → ℕ → ℕ} (hp₀ : BinaryIterateBound H b 3 p₀) {C₀ : ℕ → ℕ}
    (hC₀ : UnaryIterateBound H b 22 C₀) {p₁ : ℕ → ℕ} (hp₁ : UnaryIterateBound H b 3 p₁) {k' : ℕ → ℕ → ℕ} (hk' : BinaryIterateBound H b 30 k')
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    cotangentHeightThreshold B T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 865] b := by
  unfold cotangentHeightThreshold
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hB
    | apply hT | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply six_function_bound_le_iterate_846 h
    | apply h.val_add_le | apply h.val_prod_le_add

theorem section_binary_core_le_iterate_868 {B : ℕ → ℕ} (hB : UnaryIterateBound H b 10 B) {G : ℕ → ℕ} (hG : UnaryIterateBound H b 10 G)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    eliminationBound3 B G x y ≤ H^[n + 868] b := by
  unfold eliminationBound3
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hB
    | apply hG | apply seven_function_bound_le_iterate_865 h | apply binary_of_unary_le_iterate_39 h
    | apply growth_composite_le_iterate_18 h | apply binary_of_two_unaries_le_iterate_109 h | apply growth_composite_le_iterate_34 h
    | apply auxiliary_unary_le_iterate_19 h | apply section_binary_le_iterate_27 h

theorem section_binary_assembly_le_iterate {boundFn6 : ℕ → ℕ} (hUnaryBound : UnaryIterateBound H b 148 boundFn6) {J₀ : ℕ → ℕ → ℕ} (hJ₀ : BinaryIterateBound H b 871 J₀)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polyFamilyHeightThreshold boundFn6 J₀ x y ≤ H^[n + 1176] b := by
  unfold polyFamilyHeightThreshold
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply hUnaryBound | apply hJ₀ | apply h.val_add_le
    | apply h.val_prod_le_add | apply h.twice_pow_le

theorem section_binary_input_le_iterate {B : ℕ → ℕ} (hB : UnaryIterateBound H b 7 B) {G : ℕ → ℕ} (hG : UnaryIterateBound H b 7 G)
    {G₁ : ℕ → ℕ} (hG₁ : UnaryIterateBound H b 7 G₁) {G₂ : ℕ → ℕ} (hG₂ : UnaryIterateBound H b 7 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    composedEliminationBound B G G₁ G₂ x y ≤ H^[n + 1179] b := by
  unfold composedEliminationBound
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply hB | apply hG | apply hG₁ | apply hG₂
    | apply section_binary_assembly_le_iterate h | apply three_function_bound_le_iterate_145 h | apply growth_composite_le_iterate_18 h
    | apply section_binary_core_le_iterate_868 h

theorem section_ternary_input_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    equationSizeBound x y z ≤ H^[n + 140] b := by
  have step : ∀ c, growthBound7 c ≤ H^[6] c := fun c => by
    have hc : c ≤ H^[0] c := le_rfl
    unfold growthBound7
    repeat' with_reducible first
      | exact h.up hc (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add
      | apply h.twice_pow_le
  refine h.up (h.iterate_bound_of_recurrence 6 (i := n + 5) (n := 20) (x := fun j => growthBound7^[j] (x + y + z + 2)) ?_ fun j _ => ?_)
    (by omega)
  · exact h.val_add_le (h.up (h.val_add_le (h.val_add_le hx hy) (h.up hz (by omega))) (by omega))
      (le_iterate_of_le_thousand h (by decide) (by omega))
  · rw [Function.iterate_succ_apply']
    exact step _

theorem section_five_arg_le_iterate_31 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (hWitness : v ≤ H^[n] b) :
    auxWittDegreeBound x y z u v ≤ H^[n + 31] b := by
  unfold auxWittDegreeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply h.val_add_le | apply h.val_prod_le_add

theorem section_binary_input_le_iterate_36 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    doubledWittDegreeBound x y ≤ H^[n + 36] b := by
  unfold doubledWittDegreeBound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply section_five_arg_le_iterate_31 h
    | apply h.val_prod_le_add

end ArithmeticCore.Effective.TranscendenceBasisAlgSize
