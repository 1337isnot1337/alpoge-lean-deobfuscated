/- Reading edition
Bounds weighted error terms at scale T = R³⁰ by βR⁻¹⁴⁰ and controls the logarithm of
quantities bounded by T⁶².
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace ZeroEstimates.Field.Quantitative2.LowerBound.WeightedErrorBounds


theorem weighted_neg_twenty_le_beta_neg_pow {cardBound2 T β Q : ℝ} (hT : 100 ≤ cardBound2) (hTEq5 : T = cardBound2 ^ 30) (hβ : 0 < β) (hQPos9 : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * cardBound2 ^ (-140 : ℤ) := by
  have hPos12 : 0 < cardBound2 := by linarith
  have h1 : (1 : ℝ) ≤ cardBound2 := by linarith
  have e1 : T ^ (-20 : ℤ) = (cardBound2 ^ 600)⁻¹ := by
    rw [hTEq5, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : cardBound2 ^ (-140 : ℤ) = (cardBound2 ^ 140)⁻¹ := by
    rw [zpow_neg]; norm_num
  have hQ' : Q ≤ cardBound2 ^ 30 := hTEq5 ▸ hQ
  have hPowLower8 : (100 : ℝ) ≤ cardBound2 ^ 430 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : 20 * Q * cardBound2 ^ 140 ≤ cardBound2 ^ 600 := by
    have hs : cardBound2 ^ 600 = cardBound2 ^ 30 * cardBound2 ^ 140 * cardBound2 ^ 430 := by ring
    have hp : 0 < cardBound2 ^ 140 := by positivity
    have hp2 : 0 < cardBound2 ^ 30 * cardBound2 ^ 140 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, show Q * (20 * β * (cardBound2 ^ 600)⁻¹) = β * (20 * Q / cardBound2 ^ 600) by ring]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem add_one_mul_T_neg_eight_le_neg_pow {cardBound2 T x : ℝ} (hT : 100 ≤ cardBound2) (hTEq5 : T = cardBound2 ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ cardBound2 ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ cardBound2 ^ (-200 : ℤ) := by
  have hPos12 : 0 < cardBound2 := by linarith
  have h1 : (1 : ℝ) ≤ cardBound2 := by linarith
  have e1 : T ^ (-8 : ℤ) = (cardBound2 ^ 240)⁻¹ := by
    rw [hTEq5, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : cardBound2 ^ (-200 : ℤ) = (cardBound2 ^ 200)⁻¹ := by
    rw [zpow_neg]; norm_num
  have h3 : (1 : ℝ) ≤ cardBound2 ^ 3 := one_le_pow₀ h1
  have hx3 : x ≤ cardBound2 ^ 3 := by
    have hSixthEqCubeSq : cardBound2 ^ 6 = (cardBound2 ^ 3) ^ 2 := by ring
    nlinarith
  have hPowLower8 : (100 : ℝ) ≤ cardBound2 ^ 37 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : (x + 1) * cardBound2 ^ 200 ≤ cardBound2 ^ 240 := by
    have hs : cardBound2 ^ 240 = cardBound2 ^ 3 * cardBound2 ^ 200 * cardBound2 ^ 37 := by ring
    have hp : 0 < cardBound2 ^ 200 := by positivity
    have hp2 : 0 < cardBound2 ^ 3 * cardBound2 ^ 200 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

theorem weighted_product_le_beta_neg_pow {cardBound2 T β loNN x : ℝ} (hT : 100 ≤ cardBound2) (hTEq5 : T = cardBound2 ^ 30) (hβ : 0 < β) (hUnitNonneg : 0 ≤ loNN)
    (hLoCoe3 : loNN ≤ β * cardBound2 ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ cardBound2 ^ 6) :
    cardBound2 ^ (-40 : ℤ) * loNN * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * cardBound2 ^ (-140 : ℤ) := by
  have hPos12 : 0 < cardBound2 := by linarith
  have h1 : (1 : ℝ) ≤ cardBound2 := by linarith
  have hn := add_one_mul_T_neg_eight_le_neg_pow hT hTEq5 hx0 hx
  have ha : 0 ≤ (x + 1) * T ^ (-8 : ℤ) := by
    have : 0 < T := by rw [hTEq5]; positivity
    positivity
  have hNegFortyPowEqInv : cardBound2 ^ (-40 : ℤ) = (cardBound2 ^ 40)⁻¹ := by rw [zpow_neg]; norm_num
  have hNegTwoHundredPowEqInv : cardBound2 ^ (-200 : ℤ) = (cardBound2 ^ 200)⁻¹ := by rw [zpow_neg]; norm_num
  have hNegPowEqInv2 : cardBound2 ^ (-140 : ℤ) = (cardBound2 ^ 140)⁻¹ := by rw [zpow_neg]; norm_num
  rw [hNegTwoHundredPowEqInv] at hn
  rw [hNegFortyPowEqInv, hNegPowEqInv2]
  calc (cardBound2 ^ 40)⁻¹ * loNN * ((x + 1) * T ^ (-8 : ℤ))
      ≤ (cardBound2 ^ 40)⁻¹ * (β * cardBound2 ^ 2) * (cardBound2 ^ 200)⁻¹ := by gcongr
    _ = β * (cardBound2 ^ 238)⁻¹ := by field_simp
    _ ≤ β * (cardBound2 ^ 140)⁻¹ := by
        gcongr <;> first | exact h1 | norm_num

theorem log_one_add_le_sq_of_le_pow {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hTPos : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ T := by linarith
  have p : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ h1
  have hsq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have hOneAddHLeTPow : 1 + h ≤ T ^ 64 := by
    have q : T ^ 64 = T ^ 62 * T ^ 2 := by ring
    rw [q]
    nlinarith
  calc Real.log (1 + h) ≤ Real.log (T ^ 64) := Real.log_le_log (by linarith) hOneAddHLeTPow
    _ = 64 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 64 * (T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos hTPos
    _ ≤ T ^ 2 := by nlinarith

end ZeroEstimates.Field.Quantitative2.LowerBound.WeightedErrorBounds
