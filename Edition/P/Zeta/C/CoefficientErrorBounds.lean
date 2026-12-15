/- Reading edition
Within the base regime, shows C2 log T + 2rr ≤ 3Θ and that a coefficient-weighted sum of
small error terms is at most √η.
-/

module
public import P.Zeta.B.BaseParameterInequalities

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base

variable {T h Y bound12 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y bound12 Θ η s c K n)
include b

theorem coeff_log_add_le_three_theta {C₂ rr : ℝ} (hC₂ : |C₂| ≤ K) (hRrLe3 : rr ≤ bound12) : C₂ * Real.log T + 2 * rr ≤ 3 * Θ := by
  have hL := b.one_le_log_T
  have h1 : C₂ * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans hC₂) (by linarith)
  have h2 := b.K_mul_log_le_n
  have h3 := b.n_le_scale_bound
  have h4 := b.hScaleBoundLeTheta
  linarith

theorem error_terms_le_sqrt_eta {C₂ errScale auxBound7 r rr o : ℝ} (hC₂ : |C₂| ≤ K) (hThetaPowLe3 : Θ ^ 100 * errScale ≤ η) (hAuxLe5 : auxBound7 ≤ errScale) (hAuxNonneg8 : 0 ≤ auxBound7)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (hRrNonneg : 0 ≤ rr) (hRrLe3 : rr ≤ bound12) (hONonneg : 0 ≤ o) (hoLeInvSqrt : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₂ * auxBound7 + C₂ * η * Real.sqrt (r * bound12) + C₂ * Real.sqrt (rr + 1) * o + C₂ * T⁻¹ ≤ Real.sqrt η := by
  have hCK : C₂ ≤ K := (le_abs_self C₂).trans hC₂
  have hK1 := b.hOneLeK9
  have hBFirst := b.hScaleLower5
  have hScaleSpec := b.hScaleBoundLeTheta
  have hη := b.etaPos
  have hT := b.T_pos
  have t1 : C₂ * auxBound7 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK hAuxNonneg8).trans (b.K_mul_le_sqrt_eta hThetaPowLe3 hAuxLe5 hAuxNonneg8)
  have hSqrtProductLeScale : Real.sqrt (r * bound12) ≤ bound12 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : r ≤ bound12 := hr.trans b.n_le_scale_bound
    nlinarith
  have t2 : C₂ * η * Real.sqrt (r * bound12) ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (r * bound12) := Real.sqrt_nonneg _
    calc C₂ * η * Real.sqrt (r * bound12) ≤ K * η * Real.sqrt (r * bound12) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hη.le) hs0
      _ ≤ K * η * bound12 := mul_le_mul_of_nonneg_left hSqrtProductLeScale (by positivity)
      _ ≤ Real.sqrt η / 100 := b.K_eta_scale_le
  have hTRpowNonneg : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have hSqrtAddOneLeTheta : Real.sqrt (rr + 1) ≤ Θ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hSqrtErrorLe : C₂ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    calc C₂ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * o :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hs0) hONonneg
      _ ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hoLeInvSqrt (by positivity)
      _ ≤ Real.sqrt η / 100 := b.mul_rpow_neg_half_le hx
  have hInvTErrorLe : C₂ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have hx : K ≤ K * Θ ^ 2 := by
      have : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc C₂ * T⁻¹ ≤ K * T⁻¹ := mul_le_mul_of_nonneg_right hCK (inv_nonneg.mpr hT.le)
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left b.inv_T_le_rpow_neg_half (by linarith)
      _ ≤ Real.sqrt η / 100 := b.mul_rpow_neg_half_le hx
  have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  linarith

end ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base
