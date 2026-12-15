/- Reading edition
Within the base regime, bounds a weighted sum of small error terms by (Cε+√η)m and shows
10·Yⁿ·T ≤ τ·2^E when E is large enough relative to n log Y.
-/

module
public import P.Zeta.B.BaseParameterInequalities

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base

variable {T h Y bound12 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y bound12 Θ η s c K n)
include b

set_option maxHeartbeats 400000 in
theorem combined_error_le_mul_add_sqrt {C₃ errScale auxTerm4 r rr o a ρ ε m C : ℝ} (hAbsCLeK : |C₃| ≤ K) (hThetaPowLe3 : Θ ^ 100 * errScale ≤ η) (hAuxLe4 : auxTerm4 ≤ errScale)
    (hAuxNonneg7 : 0 ≤ auxTerm4) (hr0 : 0 ≤ r) (hr : r ≤ n) (hRrNonneg2 : 0 ≤ rr) (hRrLe2 : rr ≤ bound12) (hONonneg : 0 ≤ o)
    (hoLeInvSqrt : o ≤ T ^ (-(1 / 2 : ℝ))) (ha : a = 7 / 5 * h) (hOneLeRho6 : 1 ≤ ρ) (hε : 0 ≤ ε) (hm : 1 ≤ m) (hC : |C₃| ≤ C) :
    (C₃ * (ε + 2 / T) + C₃ * auxTerm4 + C₃ * η * Real.sqrt (r * bound12) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹) * m +
        C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + auxTerm4) ≤ (C * ε + Real.sqrt η) * m := by
  have hK' : C₃ ≤ K := (le_abs_self C₃).trans hAbsCLeK
  have hCThreeLeC : C₃ ≤ C := (le_abs_self C₃).trans hC
  have key : ∀ x : ℝ, 0 ≤ x → C₃ * x ≤ K * x := fun x hx => mul_le_mul_of_nonneg_right hK' hx
  have hK1 := b.hOneLeK9
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.hundred_le_Theta
  have hBFirst := b.hScaleLower5
  have hBaseCondition := b.hScaleBoundLeTheta
  have hT := b.T_pos
  have hAuxBound := b.inv_T_le_rpow_neg_half
  have hInvTNonneg : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hη := b.etaPos
  have hSqrtRrAddOneNonneg : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
  have hq : Real.sqrt (rr + 1) ≤ Θ + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hRrLe2, hBaseCondition, hΘ, hRrNonneg2]
  have hTwiceThetaAddOneLeSq : 2 * (Θ + 1) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have hKLeKThetaSq : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (by nlinarith only [hΘ])
  have t1 : C₃ * (ε + 2 / T) ≤ C * ε + Real.sqrt η / 100 := by
    have h2 : C₃ * (2 / T) ≤ Real.sqrt η / 100 := by
      have h1 : C₃ * (2 / T) ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
        calc C₃ * (2 / T) ≤ K * (2 / T) := key _ (div_nonneg (by norm_num) hT.le)
          _ = (2 * K) * T⁻¹ := by ring
          _ ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hAuxBound (by linarith)
      exact h1.trans (b.mul_rpow_neg_half_le (by linarith only [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ ^ 2 by nlinarith only [hΘ]) hK0]))
    rw [mul_add]; linarith only [h2, mul_le_mul_of_nonneg_right hCThreeLeC hε]
  have hCThreeSevenLe : C₃ * auxTerm4 ≤ Real.sqrt η / 100 := (key auxTerm4 hAuxNonneg7).trans (b.K_mul_le_sqrt_eta hThetaPowLe3 hAuxLe4 hAuxNonneg7)
  have hEtaSqrtScaleLe : C₃ * η * Real.sqrt (r * bound12) ≤ Real.sqrt η / 100 := by
    have hs : Real.sqrt (r * bound12) ≤ bound12 := by
      have hRLeScale : r ≤ bound12 := hr.trans b.n_le_scale_bound
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right hRLeScale (by linarith : (0 : ℝ) ≤ bound12)]
    calc C₃ * η * Real.sqrt (r * bound12) = C₃ * (η * Real.sqrt (r * bound12)) := by ring
      _ ≤ K * (η * Real.sqrt (r * bound12)) := key _ (mul_nonneg hη.le (Real.sqrt_nonneg _))
      _ ≤ K * (η * bound12) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left   hs hη.le) hK0
      _ = K * η * bound12 := by ring
      _ ≤ Real.sqrt η / 100 := b.K_eta_scale_le
  have hSqrtRrTermLe : C₃ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    calc C₃ * Real.sqrt (rr + 1) * o = C₃ * (Real.sqrt (rr + 1) * o) := by ring
      _ ≤ K * (Real.sqrt (rr + 1) * o) := key _ (mul_nonneg hSqrtRrAddOneNonneg hONonneg)
      _ = (K * Real.sqrt (rr + 1)) * o := by ring
      _ ≤ (K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hoLeInvSqrt (mul_nonneg hK0 hSqrtRrAddOneNonneg)
      _ ≤ Real.sqrt η / 100 :=
          b.mul_rpow_neg_half_le (mul_le_mul_of_nonneg_left (hq.trans (by linarith)) hK0)
  have hCThreeInvTLe : C₃ * T⁻¹ ≤ Real.sqrt η / 100 := by
    calc C₃ * T⁻¹ ≤ K * T⁻¹ := key _ hInvTNonneg
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hAuxBound hK0
      _ ≤ Real.sqrt η / 100 := b.mul_rpow_neg_half_le hKLeKThetaSq
  have hSqrtEtaNonneg : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hA : C₃ * (ε + 2 / T) + C₃ * auxTerm4 + C₃ * η * Real.sqrt (r * bound12) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹ ≤
      C * ε + Real.sqrt η / 2 := by linarith only [t1, hCThreeSevenLe, hEtaSqrtScaleLe, hSqrtRrTermLe, hCThreeInvTLe, hSqrtEtaNonneg]
  have hTLeARho : T ≤ a * ρ := by
    rw [ha]
    have h1 := b.one_le_h
    linarith only [b.T_le_h, h1, mul_le_mul_of_nonneg_left hOneLeRho6 (by linarith : (0 : ℝ) ≤ h)]
  have hARhoPos : 0 < a * ρ := lt_of_lt_of_le hT hTLeARho
  have hinv : 1 / (a * ρ) ≤ T⁻¹ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hT hTLeARho
  have hErrorSumNonneg : 0 ≤ Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + auxTerm4 :=
    add_nonneg (add_nonneg (mul_nonneg hSqrtRrAddOneNonneg (add_nonneg hONonneg hInvTNonneg)) (one_div_nonneg.mpr hARhoPos.le)) hAuxNonneg7
  have hB : C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + auxTerm4) ≤ Real.sqrt η / 2 := by
    have s1 : K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ Real.sqrt η / 100 := by
      calc K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ K * (Real.sqrt (rr + 1) * (2 * T ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hSqrtRrAddOneNonneg) hK0
        _ = (2 * K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ Real.sqrt η / 100 := b.mul_rpow_neg_half_le (by
            linarith only [mul_le_mul_of_nonneg_left (show 2 * Real.sqrt (rr + 1) ≤ Θ ^ 2 by linarith only [hq, hTwiceThetaAddOneLeSq]) hK0])
    have s2 : K * (1 / (a * ρ)) ≤ Real.sqrt η / 100 :=
      (mul_le_mul_of_nonneg_left hinv hK0).trans
        ((mul_le_mul_of_nonneg_left hAuxBound hK0).trans (b.mul_rpow_neg_half_le hKLeKThetaSq))
    have hKSevenLe : K * auxTerm4 ≤ Real.sqrt η / 100 := b.K_mul_le_sqrt_eta hThetaPowLe3 hAuxLe4 hAuxNonneg7
    calc C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + auxTerm4)
        ≤ K * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + auxTerm4) := key _ hErrorSumNonneg
      _ = K * (Real.sqrt (rr + 1) * (o + T⁻¹)) + K * (1 / (a * ρ)) + K * auxTerm4 := by ring
      _ ≤ Real.sqrt η / 2 := by linarith only [s1, s2, hKSevenLe, hSqrtEtaNonneg]
  have hm0 : 0 ≤ m := by linarith
  calc _ ≤ (C * ε + Real.sqrt η / 2) * m + Real.sqrt η / 2 * m :=
        add_le_add (mul_le_mul_of_nonneg_right hA hm0)
          (hB.trans (le_mul_of_one_le_right (by linarith) hm))
    _ = (C * ε + Real.sqrt η) * m := by ring

theorem ten_mul_Y_pow_le {τ : ℝ} {E : ℕ} (hτ : h⁻¹ ≤ τ) (hlo : 3 * (n : ℝ) * Real.log Y ≤ E * Real.log 2) :
    10 * Y ^ n * T ≤ τ * (2 : ℝ) ^ E := by
  have hh := b.one_le_h
  have hHPos : 0 < h := by linarith
  have hT := b.hundred_le_T
  have hYLowerPos := b.mul_T_pos
  have hYPos : 0 < Y := lt_of_lt_of_le hYLowerPos b.hScaledLe9
  have hTenLeHT : (10 : ℝ) ≤ h * T := by nlinarith
  have hHTEstimate := b.log_mul_le_log_Y
  have hOneLeLogHT : 1 ≤ Real.log (h * T) := b.one_le_log_T.trans b.log_square_le_of_size
  have hLogTenLe : Real.log 10 ≤ Real.log (h * T) := Real.log_le_log (by norm_num) hTenLeHT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast b.hNBound5
  have h2n : 2 * Real.log Y ≤ n * Real.log Y := mul_le_mul_of_nonneg_right hn2 (by linarith)
  have hP0 : 0 < 10 * (h * T) * Y ^ n := by positivity
  have hP : 10 * (h * T) * Y ^ n ≤ (2 : ℝ) ^ E := by
    rw [← Real.log_le_log_iff hP0 (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hYLowerPos.ne', Real.log_pow, Real.log_pow]
    linarith only [hlo, h2n, hLogTenLe, hHTEstimate, hOneLeLogHT]
  have e : 10 * Y ^ n * T = (10 * (h * T) * Y ^ n) * h⁻¹ := by
    rw [show 10 * (h * T) * Y ^ n * h⁻¹ = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ hHPos.ne', mul_one]
  rw [e, mul_comm τ]
  exact mul_le_mul hP hτ (inv_nonneg.mpr hHPos.le) (by positivity)

end ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base
