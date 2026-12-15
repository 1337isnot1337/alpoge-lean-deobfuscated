/- Reading edition
Bounds the combined approximation and reduction errors by a scaled expression involving
the nonnegative slack parameter and T⁻⁸.
-/

module
public import P.Zeta.S.SmallDigitCapData

@[expose] public section

noncomputable section

namespace ZetaTheory.SmallDigitFold.CapOrderArithmetic

theorem combined_error_le_scaled_theta {T β a hi eps3 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ eps3) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (eps3 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (eps3 + T ^ (-8 : ℤ)) := by
  have hTPos : 0 < T := by linarith
  have hOneLeT : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with hXDef5
  have hXPos : 0 < X := zpow_pos hTPos _
  have hTNegEightEqTX : T ^ (-8 : ℤ) = T * X := by
    rw [hXDef5, ← zpow_one_add₀ hTPos.ne']; norm_num
  have hTNineMulXEqOne : T ^ 9 * X = 1 := by
    rw [hXDef5, ← zpow_natCast, ← zpow_add₀ hTPos.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hEightSqrtTLeT : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt hTPos.le
    nlinarith
  rw [hTNegEightEqTX]
  have h1 : hi * a * eps3 ≤ a * (β * T ^ 2) * eps3 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hEightSqrtTLeT hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hFourteenLeTPow : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have hScaledBetaLeScaledA : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have hBetaProductFactor : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [hBetaProductFactor, hTNineMulXEqOne, mul_one] at hScaledBetaLeScaledA
    have hFourteenBetaSqPowLe : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

end ZetaTheory.SmallDigitFold.CapOrderArithmetic
