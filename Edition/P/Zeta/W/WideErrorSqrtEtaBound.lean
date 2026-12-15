/- Reading edition
Within the base regime, proves a sum of coefficient-weighted error terms, including
square-root tail terms in powers of T, is at most √η.
-/

module
public import P.Zeta.B.BaseParameterInequalities

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base

variable {T h Y bound12 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y bound12 Θ η s c K n)
include b

theorem wide_error_terms_le_sqrt_eta {C₄ errScale errTerm5 r rr o : ℝ} (hCAbsLe : |C₄| ≤ K) (hThetaPowLe3 : Θ ^ 100 * errScale ≤ η) (hEightAux : errTerm5 ≤ errScale) (hSmallNonneg : 0 ≤ errTerm5)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (hRrNonneg : 0 ≤ rr) (hRrLe : rr ≤ bound12) (hONonneg : 0 ≤ o) (hoLeInvSqrt : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₄ * errTerm5 + C₄ * η * Real.sqrt (r * bound12) + C₄ * Real.sqrt (rr + 1) * o + C₄ * T⁻¹ +
        C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
          Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤ Real.sqrt η := by
  have hT := b.T_pos
  have hOneLeT : (1 : ℝ) ≤ T := by linarith [b.hundred_le_T]
  have hK := b.hOneLeK9
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.hundred_le_Theta
  have hBFirst := b.hScaleLower5
  have hBSecond := b.hScaleBoundLeTheta
  have hCK : C₄ ≤ K := (le_abs_self C₄).trans hCAbsLe
  have hSqrtEtaNonneg : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hTRpowNonneg : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have t1 : C₄ * errTerm5 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK hSmallNonneg).trans (b.K_mul_le_sqrt_eta hThetaPowLe3 hEightAux hSmallNonneg)
  have hsr : Real.sqrt (r * bound12) ≤ bound12 := by
    rw [Real.sqrt_le_left (by linarith)]
    have hRLe : r ≤ bound12 := hr.trans b.n_le_scale_bound
    nlinarith
  have t2 : C₄ * η * Real.sqrt (r * bound12) ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * η ≤ K * η := mul_le_mul_of_nonneg_right hCK b.etaPos.le
    have h2 : C₄ * η * Real.sqrt (r * bound12) ≤ K * η * bound12 :=
      mul_le_mul h1 hsr (Real.sqrt_nonneg _) (mul_nonneg hK0 b.etaPos.le)
    exact h2.trans b.K_eta_scale_le
  have hErrLe : C₄ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs1 : Real.sqrt (rr + 1) ≤ rr + 1 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h1 : C₄ * Real.sqrt (rr + 1) ≤ K * Real.sqrt (rr + 1) :=
      mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)
    have h2 : C₄ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul h1 hoLeInvSqrt hONonneg (mul_nonneg hK0 (Real.sqrt_nonneg _))
    have hRrLeThetaSq : rr + 1 ≤ Θ ^ 2 := by nlinarith
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left (hs1.trans hRrLeThetaSq) hK0
    exact h2.trans (b.mul_rpow_neg_half_le hx)
  have hInvTLe : C₄ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * T⁻¹ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hCK b.inv_T_le_rpow_neg_half (inv_nonneg.2 hT.le) hK0
    have hx : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (one_le_pow₀ (by linarith))
    exact h1.trans (b.mul_rpow_neg_half_le hx)
  have hRpowThreeQuarters : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4 : ℝ)) := by
    rw [← Real.rpow_mul hT.le]; norm_num
  have hRpowMul : T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (-(2999 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hT]; norm_num
  have p1 : T ^ (-(9 / 4 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have p2 : T ^ (-(2999 / 1000 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have e2 : T ^ (-2 : ℝ) = T ^ (-1 : ℝ) * T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hT]; norm_num
  have hm0 : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT.le _
  have hsq : Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      2 * T ^ (-1 : ℝ) := by
    rw [hRpowThreeQuarters, hRpowMul]
    calc Real.sqrt (3 * T ^ (-(9 / 4 : ℝ)) + T ^ (-(2999 / 1000 : ℝ)))
        ≤ Real.sqrt ((2 * T ^ (-1 : ℝ)) * (2 * T ^ (-1 : ℝ))) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * T ^ (-1 : ℝ) := Real.sqrt_mul_self (mul_nonneg (by norm_num) hm0)
  have hTPowMulInv : T ^ (1 / 100 : ℝ) * (2 * T ^ (-1 : ℝ)) = 2 * T ^ (-(99 / 100 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hT]; norm_num
  have hRpowLe : T ^ (-(99 / 100 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hb : T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      3 * T ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hT.le (1 / 100 : ℝ))
    linarith
  have hSumNonneg : 0 ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) :=
    add_nonneg hTRpowNonneg (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _))
  have hMainLe : C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤
      Real.sqrt η / 100 := by
    have h1 : C₄ * (rr + 1) ≤ K * (rr + 1) := mul_le_mul_of_nonneg_right hCK (by linarith)
    have h2 := mul_le_mul h1 hb hSumNonneg (mul_nonneg hK0 (by linarith))
    have h3 : (rr + 1) * 3 ≤ Θ ^ 2 := by nlinarith
    have hx : K * (rr + 1) * 3 ≤ K * Θ ^ 2 := by
      calc K * (rr + 1) * 3 = K * ((rr + 1) * 3) := by ring
        _ ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left h3 hK0
    calc _ ≤ K * (rr + 1) * (3 * T ^ (-(1 / 2 : ℝ))) := h2
      _ = K * (rr + 1) * 3 * T ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt η / 100 := b.mul_rpow_neg_half_le hx
  linarith

end ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base
