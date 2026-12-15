/- Reading edition
Within the base regime, bounds ratio terms R0/(aρ) plus error terms by Θ⁶, error sums by
Θo+T^(-9/10), and shows 2/(aρ) ≤ 1/T.
-/

module
public import P.Zeta.B.BaseParameterInequalities

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base

variable {T h Y bound12 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y bound12 Θ η s c K n)
include b

theorem normalized_radius_add_error_le_pow {R₀ a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (hOneLeRho8 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3) (hRrNonneg4 : 0 ≤ rr) (hRrLeScale2 : rr ≤ bound12) (hONonneg : 0 ≤ o) (hoLeOne : o ≤ 1)
    (hC₁ : |C₁| ≤ K) : R₀ / (a * ρ) + C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ Θ ^ 6 := by
  subst ha
  have hT := b.hundred_le_T
  have hTPos11 := b.T_pos
  have hTSqLePow2 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hHundredTLeH : 100 * T ≤ h := by linarith [b.hPowLeH, mul_le_mul_of_nonneg_right hT hTPos11.le]
  have hMulOneLeMulRho : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left hOneLeRho8 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hInvTwoT : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.hundred_le_Theta
  have hTwiceKSqLeTheta : 2 * K ^ 2 ≤ Θ := by linarith [b.hCLarge4, b.c_le_scale_bound, b.hScaleBoundLeTheta, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have hSqrtNonneg7 := Real.sqrt_nonneg (rr + 1)
  have hSqSqrt := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.hOneLeK9]
  have hKSqrtLe : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [hSqSqrt] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.hScaleBoundLeTheta]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hTwiceKSqLeTheta (by linarith)
    nlinarith
  have hTAux8 : 0 ≤ T⁻¹ := inv_nonneg.mpr hTPos11.le
  have hXLower2 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by linarith))
  have hTInvLeOne : T⁻¹ ≤ 1 := by
    nlinarith [mul_inv_cancel₀ (ne_of_gt hTPos11), mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) hTAux8]
  have hScaledKOffset : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right hKSqrtLe hONonneg
  have hKMulInvLeKMulOne : K * T⁻¹ ≤ K * 1 := mul_le_mul_of_nonneg_left hTInvLeOne hK0
  have h3 : 3 ≤ 7 / 5 * h * ρ := by nlinarith
  have hR : R₀ / (7 / 5 * h * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have hKMulThetaPowLe : K * Θ ^ 4 ≤ Θ * Θ ^ 4 := mul_le_mul_of_nonneg_right b.K_le_Theta (by positivity)
  have hThetaLePowFive : Θ ≤ Θ ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hSixteenMulLeThetaMul : 16 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hThetaMulPowFour : Θ * Θ ^ 4 = Θ ^ 5 := by ring
  have hThetaMulPowFive : Θ * Θ ^ 5 = Θ ^ 6 := by ring
  nlinarith [b.K_le_Theta]

theorem error_sum_le_theta_mul {a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (hOneLeRho8 : 1 ≤ ρ) (hRrNonneg4 : 0 ≤ rr) (hRrLeScale2 : rr ≤ bound12)
    (hONonneg : 0 ≤ o) (hC₁ : |C₁| ≤ K) :
    C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (a * ρ)) ≤ Θ * o + T ^ (-(9 / 10 : ℝ)) := by
  subst ha
  have hT := b.hundred_le_T
  have hTPos11 := b.T_pos
  have hTSqLePow2 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hHundredTLeH : 100 * T ≤ h := by linarith [b.hPowLeH, mul_le_mul_of_nonneg_right hT hTPos11.le]
  have hMulOneLeMulRho : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left hOneLeRho8 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hInvTwoT : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.hundred_le_Theta
  have hTwiceKSqLeTheta : 2 * K ^ 2 ≤ Θ := by linarith [b.hCLarge4, b.c_le_scale_bound, b.hScaleBoundLeTheta, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have hSqrtNonneg7 := Real.sqrt_nonneg (rr + 1)
  have hSqSqrt := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.hOneLeK9]
  have hKSqrtLe : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [hSqSqrt] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.hScaleBoundLeTheta]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hTwiceKSqLeTheta (by linarith)
    nlinarith
  have hTAux8 : 0 ≤ T⁻¹ := inv_nonneg.mpr hTPos11.le
  have hXLower2 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) ≤
      K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have hScaledKOffset : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right hKSqrtLe hONonneg
  have hKRecipLeHalfInv : K * (1 / (7 / 5 * h * ρ)) ≤ K * (T⁻¹ / 2) := mul_le_mul_of_nonneg_left (hinv.trans hInvTwoT.le) hK0
  have hs : Θ ≤ s := by simpa using b.Theta_pow_le_s (k := 1) (by norm_num)
  have hSLePowTenThousand : s ≤ s ^ 10000 := b.s_le_pow (by norm_num)
  have hSPowEqTenthRoot : s ^ 10000 = T ^ (1 / 10 : ℝ) := by rw [b.s_pow_eq_T_rpow]; norm_num
  have hTwiceKLeTheta : 2 * K ≤ Θ := by nlinarith [b.hCLarge4, b.c_le_scale_bound, b.hScaleBoundLeTheta, b.hOneLeK9]
  have hTwiceKInvTLe : 2 * K * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) hTAux8
  have hTNegNineTenths : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos11]; norm_num
  have eK : K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) =
      K * Real.sqrt (rr + 1) * o + K * T⁻¹ + K * (1 / (7 / 5 * h * ρ)) := by ring
  have hKMulHalfInv : K * (T⁻¹ / 2) = K * T⁻¹ / 2 := by ring
  have hKInvTNonneg : 0 ≤ K * T⁻¹ := mul_nonneg hK0 hTAux8
  rw [hTNegNineTenths]
  linarith

theorem two_div_le_inv_T {a ρ : ℝ} (ha : a = 7 / 5 * h) (hOneLeRho8 : 1 ≤ ρ) : 2 / (a * ρ) ≤ T⁻¹ := by
  subst ha
  have hT := b.hundred_le_T
  have hTPos11 := b.T_pos
  have hTSqLePow2 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hHundredTLeH : 100 * T ≤ h := by linarith [b.hPowLeH, mul_le_mul_of_nonneg_right hT hTPos11.le]
  have hMulOneLeMulRho : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left hOneLeRho8 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hInvTwoT : 1 / (2 * T) = T⁻¹ / 2 := by ring
  calc 2 / (7 / 5 * h * ρ) = 2 * (1 / (7 / 5 * h * ρ)) := by ring
    _ ≤ 2 * (T⁻¹ / 2) := by linarith
    _ = T⁻¹ := by ring

end ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base
