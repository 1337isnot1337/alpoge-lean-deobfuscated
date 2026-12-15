/- Reading edition
Bounds a sum of three error terms by T⁻³¹, estimates exponential decay from below, and
absorbs a factor of two into T⁻³⁰.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZeroEstimates.Field.Quantitative2.LowerBound

theorem combined_error_le_zpow_neg31 {cardBound β loNN nN baseNormSq : ℝ} (hT : 100 ≤ cardBound) (hβ : 1 ≤ β) (hLoCoe3 : β ≤ loNN) (hNNonneg5 : 0 ≤ nN)
    (hN : nN ≤ cardBound ^ 6) (hPairHeightNonneg : 0 ≤ baseNormSq) (hU : baseNormSq ≤ cardBound ^ 6) :
    cardBound ^ (-40 : ℤ) * (nN + baseNormSq) / 2 + 12 * (β * cardBound ^ (-140 : ℤ)) / ((cardBound ^ (-40 : ℤ)) ^ 2 * loNN) +
      2 * cardBound ^ (-200 : ℤ) / cardBound ^ (-40 : ℤ) ≤ cardBound ^ (-31 : ℤ) := by
  have hTPos4 : 0 < cardBound := by linarith
  have hOneLeCardBound : 1 ≤ cardBound := by linarith
  have hCardBoundNeZero : cardBound ≠ 0 := hTPos4.ne'
  have hParamPos : 0 < loNN := by linarith
  have hp : ∀ k : ℤ, 0 < cardBound ^ k := fun k => zpow_pos hTPos4 k
  have h1 : cardBound ^ (-40 : ℤ) * (nN + baseNormSq) / 2 ≤ cardBound ^ (-34 : ℤ) := by
    have hCardBoundPowProduct : cardBound ^ (-40 : ℤ) * cardBound ^ (6 : ℕ) = cardBound ^ (-34 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hCardBoundNeZero]; norm_num
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * cardBound ^ (-140 : ℤ)) / ((cardBound ^ (-40 : ℤ)) ^ 2 * loNN) ≤ 12 * cardBound ^ (-60 : ℤ) := by
    have hsq : (cardBound ^ (-40 : ℤ)) ^ 2 * cardBound ^ (-60 : ℤ) = cardBound ^ (-140 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hCardBoundNeZero]; norm_num
    have hq : 0 < (cardBound ^ (-40 : ℤ)) ^ 2 * cardBound ^ (-60 : ℤ) := by
      have := hp (-40); have := hp (-60); positivity
    have hd : 0 < (cardBound ^ (-40 : ℤ)) ^ 2 * loNN := by
      have := hp (-40); positivity
    rw [div_le_iff₀ hd, ← hsq]
    have c := mul_le_mul_of_nonneg_left hLoCoe3 hq.le
    nlinarith
  have h3 : 2 * cardBound ^ (-200 : ℤ) / cardBound ^ (-40 : ℤ) = 2 * cardBound ^ (-160 : ℤ) := by
    rw [div_eq_iff (hp _).ne', mul_assoc, ← zpow_add₀ hCardBoundNeZero]; norm_num
  have hCardBoundNegPowLe : cardBound ^ (-60 : ℤ) ≤ cardBound ^ (-34 : ℤ) := zpow_le_zpow_right₀ hOneLeCardBound (by norm_num)
  have hNegPowLe3 : cardBound ^ (-160 : ℤ) ≤ cardBound ^ (-34 : ℤ) := zpow_le_zpow_right₀ hOneLeCardBound (by norm_num)
  have h31 : cardBound ^ (3 : ℕ) * cardBound ^ (-34 : ℤ) = cardBound ^ (-31 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hCardBoundNeZero]; norm_num
  have hc : (100 : ℝ) ^ 3 ≤ cardBound ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have hFifteenLeCardBoundCube : (15 : ℝ) ≤ cardBound ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right hFifteenLeCardBoundCube (hp (-34)).le
  linarith

theorem beta_div_two_mul_le_exp_gap {cardBound η β : ℝ} (hT : 0 < cardBound) (hη : cardBound⁻¹ ≤ η) (hEtaLe : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * cardBound) ≤ (1 - Real.exp (-η)) * β := by
  have hEtaPos : 0 < η := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv : (Real.exp η)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc : cardBound⁻¹ / 2 ≤ 1 - Real.exp (-η) := by
    rw [Real.exp_neg]; linarith
  have he : β / (2 * cardBound) = (cardBound⁻¹ / 2) * β := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hc hβ

theorem two_mul_zpow_neg31_le_zpow_neg30 {cardBound : ℝ} (hT : 2 ≤ cardBound) : 2 * cardBound ^ (-31 : ℤ) ≤ cardBound ^ (-30 : ℤ) := by
  have hTPos4 : 0 < cardBound := by linarith
  have h : cardBound ^ (-30 : ℤ) = cardBound ^ (-31 : ℤ) * cardBound := by
    rw [← zpow_add_one₀ hTPos4.ne']; norm_num
  have hp := zpow_pos hTPos4 (-31 : ℤ)
  rw [h]; nlinarith

end ZeroEstimates.Field.Quantitative2.LowerBound
