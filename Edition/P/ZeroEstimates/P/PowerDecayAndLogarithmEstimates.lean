/- Reading edition
Derives negative power bounds at the thirtieth power scale and bounds log(1 + h) by T²
when 0 ≤ h ≤ T⁶² and T ≥ 100.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZeroEstimates.Field.Quantitative2.LowerBound.PowerDecayEstimates

theorem hundred_le_T {cardBound : ℝ} (hT : 100 ≤ cardBound) : 100 ≤ cardBound ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem zpow_le_div_hundred_of_gap {cardBound : ℝ} (hT : 100 ≤ cardBound) {a b : ℤ} (hab : a + 1 ≤ b) : cardBound ^ a ≤ cardBound ^ b / 100 := by
  have h0 : 0 < cardBound := by linarith
  have h1 : cardBound ^ a = cardBound ^ b * cardBound ^ (a - b) := by rw [← zpow_add₀ h0.ne']; ring_nf
  have h2 : cardBound ^ (a - b) ≤ cardBound ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
  have h3 : cardBound ^ (-1 : ℤ) ≤ 1 / 100 := by
    rw [zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hT
  have h4 : 0 ≤ cardBound ^ b := zpow_nonneg h0.le _
  rw [h1]; nlinarith

theorem pow_thirty_zpow2 (cardBound : ℝ) (n : ℤ) : (cardBound ^ 30) ^ n = cardBound ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem add_one_mul_neg_eight_le_neg_two_hundred {cardBound x : ℝ} (hT : 100 ≤ cardBound) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ cardBound ^ 6) :
    (x + 1) * (cardBound ^ 30) ^ (-8 : ℤ) ≤ cardBound ^ (-200 : ℤ) := by
  have h0 : 0 < cardBound := by linarith
  have hx3 : x ≤ cardBound ^ 3 := by
    by_contra h
    push_neg at h
    have : (cardBound ^ 3) ^ 2 < x ^ 2 := by
      exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  have h4 : x + 1 ≤ cardBound ^ (4 : ℤ) := by
    have e : cardBound ^ 4 = cardBound ^ 3 * cardBound := pow_succ cardBound 3
    have hOneLeCardBoundCube : 1 ≤ cardBound ^ 3 := one_le_pow₀ (by linarith)
    have : cardBound ^ 3 + 1 ≤ cardBound ^ 4 := by rw [e]; nlinarith
    exact_mod_cast (show x + 1 ≤ cardBound ^ (4 : ℕ) by linarith)
  rw [pow_thirty_zpow2]
  have h5 : cardBound ^ (4 : ℤ) * cardBound ^ (30 * -8 : ℤ) = cardBound ^ (-236 : ℤ) := by
    rw [← zpow_add₀ h0.ne']; norm_num
  have hNegPowCompare := zpow_le_div_hundred_of_gap hT (a := -236) (b := -200) (by norm_num)
  have h7 : 0 ≤ cardBound ^ (30 * -8 : ℤ) := zpow_nonneg h0.le _
  have hCardBoundNegPowNonneg : 0 ≤ cardBound ^ (-200 : ℤ) := zpow_nonneg h0.le _
  nlinarith

theorem scaled_neg_pow_le_neg_pow {cardBound β : ℝ} (hT : 100 ≤ cardBound) (hβ : 0 ≤ β) :
    20 * β * (cardBound ^ 30) ^ (-20 : ℤ) ≤ β * cardBound ^ (-140 : ℤ) := by
  have h0 : 0 < cardBound := by linarith
  rw [pow_thirty_zpow2, show (30 : ℤ) * -20 = -600 by norm_num]
  have h1 := zpow_le_div_hundred_of_gap hT (a := -600) (b := -140) (by norm_num)
  have h2 : 0 ≤ cardBound ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  have h4 := mul_nonneg hβ h2
  nlinarith

theorem weighted_tail_le_beta_mul_neg_pow {cardBound β t x : ℝ} (hT : 100 ≤ cardBound) (hScalarCondition : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ cardBound ^ 6) : t * (x + 1) * (cardBound ^ 30) ^ (-8 : ℤ) ≤ β * cardBound ^ (-140 : ℤ) := by
  have h0 : 0 < cardBound := by linarith
  have h1 := add_one_mul_neg_eight_le_neg_two_hundred hT hx0 hx
  have h2 := zpow_le_div_hundred_of_gap hT (a := -200) (b := -140) (by norm_num)
  have h3 : 0 ≤ cardBound ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h4 : 0 ≤ (x + 1) * (cardBound ^ 30) ^ (-8 : ℤ) := by positivity
  calc t * (x + 1) * (cardBound ^ 30) ^ (-8 : ℤ) = t * ((x + 1) * (cardBound ^ 30) ^ (-8 : ℤ)) := by ring
    _ ≤ β * cardBound ^ (-140 : ℤ) := by nlinarith

theorem neg_forty_mul_le_beta {cardBound β loNN : ℝ} (hT : 100 ≤ cardBound) (hβ : 0 ≤ β) (hUnitNonneg2 : 0 ≤ loNN)
    (hLoCoe3 : loNN ≤ β * cardBound ^ 2) : cardBound ^ (-40 : ℤ) * loNN ≤ β := by
  have h0 : 0 < cardBound := by linarith
  have h1 : cardBound ^ (-40 : ℤ) * cardBound ^ (2 : ℤ) = cardBound ^ (-38 : ℤ) := by rw [← zpow_add₀ h0.ne']; norm_num
  have h2 : cardBound ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h3 : 0 ≤ cardBound ^ (-40 : ℤ) := zpow_nonneg h0.le _
  have h4 : (cardBound ^ (2 : ℤ)) = cardBound ^ 2 := by norm_cast
  calc cardBound ^ (-40 : ℤ) * loNN ≤ cardBound ^ (-40 : ℤ) * (β * cardBound ^ 2) := mul_le_mul_of_nonneg_left hLoCoe3 h3
    _ = β * (cardBound ^ (-40 : ℤ) * cardBound ^ (2 : ℤ)) := by rw [h4]; ring
    _ ≤ β := by rw [h1]; nlinarith

theorem log_one_add_le_sq_of_le_pow2 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hTPos : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hTPos
  push_cast at h2
  nlinarith

end ZeroEstimates.Field.Quantitative2.LowerBound.PowerDecayEstimates
