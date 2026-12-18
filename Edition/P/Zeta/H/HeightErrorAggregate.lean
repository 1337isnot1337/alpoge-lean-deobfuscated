/- Reading edition
Within the base regime, bounds a sum of three height error terms involving ρ, rounding
radius R0 and T⁶ logarithms by a constant multiple of h·M'·ρ·(deltaScaled+1).
Warning: `integratedScore` proves this bound. No integral or score appears.
-/

module

public import P.Zeta.B.BaseParameterInequalities

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base

variable {T h Y bound12 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y bound12 Θ η s c K n)
include b

theorem integratedScore {a ρ rr ν o deltaScaled M M' R₀ C₁ C₃ : ℝ} (ha : a = 7 / 5 * h) (hOneLeRho12 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hM' : M' = M * (rr + 1)) (hM1 : 1 ≤ M) (hNuNonneg3 : 0 ≤ ν) (hNuSqLe2 : ν ^ 2 ≤ M * deltaScaled) (hONonneg : 0 ≤ o) (hoLeOne : o ≤ 1)
    (hRrNonneg5 : 0 ≤ rr) (hRrLeBound : rr ≤ bound12) (hXPowNonneg2 : R₀ = 0 ∨ 1 ≤ R₀) (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3)
    (hRZeroLeHT : R₀ ≤ h * T) (hC₁ : |C₁| ≤ K) :
    C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 + C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) +
        C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤
      (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (deltaScaled + 1) := by
  have hT := b.hundred_le_T
  have hOneLeH := b.one_le_h
  have hΘ := b.hundred_le_Theta
  have hKLeTheta := b.K_le_Theta
  have hK1 := b.hOneLeK9
  have hK0 : 0 ≤ K := by linarith
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hTNonneg : 0 ≤ T := by linarith
  have hAbsCNonneg : 0 ≤ |C₁| := abs_nonneg _
  have hDeltaScaledNonneg : 0 ≤ deltaScaled := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg ν]
  have hOneLeMPrime : 1 ≤ M' := by rw [hM']; nlinarith
  have hP1 : 1 ≤ M' * ρ * (deltaScaled + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeMPrime hOneLeRho12) (by linarith)
  have hHLeScaled : h ≤ h * M' * ρ * (deltaScaled + 1) := by
    have e : h * M' * ρ * (deltaScaled + 1) = h * (M' * ρ * (deltaScaled + 1)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by linarith) hP1
  have hScaledNonneg : 0 ≤ h * M' * ρ * (deltaScaled + 1) := by linarith
  have hsq : (ν + o + 1) ^ 2 ≤ 3 * (ν ^ 2 + o ^ 2 + 1) := by
    nlinarith [sq_nonneg (ν - o), sq_nonneg (ν - 1), sq_nonneg (o - 1)]
  have hOSqLeOne : o ^ 2 ≤ 1 := by nlinarith
  have hMDeltaNonneg : 0 ≤ M * deltaScaled := mul_nonneg (by linarith) hDeltaScaledNonneg
  have hS : (ν + o + 1) ^ 2 ≤ 6 * M * (deltaScaled + 1) := by nlinarith
  have hScaledRhoNonneg : 0 ≤ 7 / 5 * h * ρ * (rr + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hQ : 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (h * M' * ρ * (deltaScaled + 1)) := by
    rw [hM']
    calc 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 7 / 5 * h * ρ * (rr + 1) * (6 * M * (deltaScaled + 1)) :=
          mul_le_mul_of_nonneg_left hS hScaledRhoNonneg
      _ = 42 / 5 * (h * (M * (rr + 1)) * ρ * (deltaScaled + 1)) := by ring
  have hQuadTermLe : C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (|C₁| * (h * M' * ρ * (deltaScaled + 1))) := by
    have hQuadFactorNonneg : 0 ≤ a * ρ * (rr + 1) * (ν + o + 1) ^ 2 := by
      rw [ha]
      exact mul_nonneg hScaledRhoNonneg (sq_nonneg _)
    calc C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 = C₁ * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := by ring
      _ ≤ |C₁| * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hQuadFactorNonneg
      _ ≤ |C₁| * (42 / 5 * (h * M' * ρ * (deltaScaled + 1))) := mul_le_mul_of_nonneg_left (by rw [ha]; exact hQ) hAbsCNonneg
      _ = 42 / 5 * (|C₁| * (h * M' * ρ * (deltaScaled + 1))) := by ring
  have hb2 : K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ ^ 8 := by
    have hThetaPowFourNonneg : 0 ≤ Θ ^ 4 := pow_nonneg hThetaNonneg 4
    have hpos : 0 ≤ 12 * K * Θ ^ 4 + 1 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hThetaPowFourNonneg) zero_le_one
    have s0 : 12 * K * Θ ^ 4 + 1 ≤ 12 * Θ * Θ ^ 4 + 1 := by nlinarith [mul_le_mul_of_nonneg_right hKLeTheta hThetaPowFourNonneg]
    have s1 : K * (12 * K * Θ ^ 4 + 1) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) := mul_le_mul hKLeTheta s0 hpos hThetaNonneg
    have hThetaSqLePowSeven : Θ ^ 2 ≤ Θ ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hHundredThetaPowLe : 100 * Θ ^ 7 ≤ Θ ^ 8 := by
      have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg hThetaNonneg 7)
    have hThetaPowSevenNonneg : 0 ≤ Θ ^ 7 := pow_nonneg hThetaNonneg 7
    calc K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) * (2 * Θ) :=
          mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = 24 * Θ ^ 7 + 2 * Θ ^ 2 := by ring
      _ ≤ Θ ^ 8 := by linarith
  have hThetaPowLeH : Θ ^ 8 ≤ h := ((b.Theta_pow_le_s (by norm_num)).trans b.s_le_T).trans b.T_le_h
  have hLogRadiusTermLe : C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) ≤ h * M' * ρ * (deltaScaled + 1) := by
    rcases hXPowNonneg2 with h0 | h1
    · rw [h0]
      simp only [mul_zero, zero_mul, zero_div]
      exact hScaledNonneg
    have hD : 140 ≤ a * ρ := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left hOneLeRho12 (by linarith : (0 : ℝ) ≤ 7 / 5 * h)
      linarith [b.T_le_h]
    have hLogTwoRNonneg : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
    have hL : Real.log (2 * R₀) ≤ 2 * Θ := by
      have l1 : Real.log (2 * R₀) ≤ Real.log (2 * (h * T)) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) b.mul_T_pos.ne'] at l1
      have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [b.log_mul_le_scaleBound, b.hScaleBoundLeTheta, b.hScaleLower5]
    have hRDivLe : R₀ / (a * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (12 * K * Θ ^ 4 + 1) * (a * ρ) = a * ρ * (12 * K * Θ ^ 4) + a * ρ := by ring
      rw [e]
      linarith
    have hRDivNonneg : 0 ≤ R₀ / (a * ρ) := div_nonneg (by linarith) (by linarith)
    have hRDivLogNonneg : 0 ≤ R₀ / (a * ρ) * Real.log (2 * R₀) := mul_nonneg hRDivNonneg hLogTwoRNonneg
    have hY : R₀ / (a * ρ) * Real.log (2 * R₀) ≤ (12 * K * Θ ^ 4 + 1) * (2 * Θ) :=
      mul_le_mul hRDivLe hL hLogTwoRNonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg hThetaNonneg 4)) zero_le_one)
    calc C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) = C₁ * (R₀ / (a * ρ) * Real.log (2 * R₀)) := by ring
      _ ≤ |C₁| * (R₀ / (a * ρ) * Real.log (2 * R₀)) := mul_le_mul_of_nonneg_right (le_abs_self _) hRDivLogNonneg
      _ ≤ K * ((12 * K * Θ ^ 4 + 1) * (2 * Θ)) := mul_le_mul hC₁ hY hRDivLogNonneg hK0
      _ = K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) := by ring
      _ ≤ h * M' * ρ * (deltaScaled + 1) := (hb2.trans hThetaPowLeH).trans hHLeScaled
  have hLogHTSqNonneg : 0 ≤ Real.log (h * T ^ 2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hOneLeH (one_le_pow₀ (by linarith)))
  have hLogHTSqLe : Real.log (h * T ^ 2) ≤ 2 * Θ := by
    have e : h * T ^ 2 = (h * T) * T := by ring
    rw [e, Real.log_mul b.mul_T_pos.ne' (by linarith)]
    linarith [b.log_mul_le_scaleBound, b.log_T_le_scaleBound, b.hScaleBoundLeTheta]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have hRrSuccSqLe : (rr + 1) ^ 2 ≤ (2 * Θ) ^ 2 := pow_le_pow_left₀ hr1 (by linarith [b.hScaleBoundLeTheta, b.hScaleLower5]) 2
  have hTPowSixNonneg : 0 ≤ T ^ 6 := pow_nonneg hTNonneg 6
  have hLogProdNonneg : 0 ≤ (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) hTPowSixNonneg) hLogHTSqNonneg
  have hLogProdLe : (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ (2 * Θ) ^ 2 * T ^ 6 * (2 * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hRrSuccSqLe hTPowSixNonneg) hLogHTSqLe hLogHTSqNonneg (mul_nonneg (sq_nonneg _) hTPowSixNonneg)
  have hKMulProdLeTPow : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) ≤ T ^ 7 := by
    have e : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) = 8 * K * Θ ^ 3 * T ^ 6 := by ring
    have hThetaCubeNonneg : 0 ≤ Θ ^ 3 := pow_nonneg hThetaNonneg 3
    have a1 : 8 * K * Θ ^ 3 ≤ 8 * Θ * Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hKLeTheta hThetaCubeNonneg
      calc 8 * K * Θ ^ 3 = 8 * (K * Θ ^ 3) := by ring
        _ ≤ 8 * (Θ * Θ ^ 3) := by linarith
        _ = 8 * Θ * Θ ^ 3 := by ring
    have a2 : 8 * Θ * Θ ^ 3 ≤ Θ ^ 5 := by
      have hThetaPowFiveEq : Θ ^ 5 = Θ * (Θ * Θ ^ 3) := by ring
      rw [hThetaPowFiveEq]
      have := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ Θ) (mul_nonneg hThetaNonneg hThetaCubeNonneg)
      calc 8 * Θ * Θ ^ 3 = 8 * (Θ * Θ ^ 3) := by ring
        _ ≤ Θ * (Θ * Θ ^ 3) := this
    have a3 : Θ ^ 5 ≤ s := b.Theta_pow_le_s (by norm_num)
    have hEightKThetaCubeLeT : 8 * K * Θ ^ 3 ≤ T := by linarith [b.s_le_T]
    rw [e]
    calc 8 * K * Θ ^ 3 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right hEightKThetaCubeLeT hTPowSixNonneg
      _ = T ^ 7 := by ring
  have hTPowSevenLeH : T ^ 7 ≤ h := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 100)).trans b.hPowLeH
  have hLogTermLe : C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ h * M' * ρ * (deltaScaled + 1) := by
    calc C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)
        = C₁ * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := by ring
      _ ≤ |C₁| * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) hLogProdNonneg
      _ ≤ K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) := mul_le_mul hC₁ hLogProdLe hLogProdNonneg hK0
      _ ≤ h * M' * ρ * (deltaScaled + 1) := (hKMulProdLeTPow.trans hTPowSevenLeH).trans hHLeScaled
  have hTotalCoeffEq : (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (deltaScaled + 1) =
      9 * (|C₁| * (h * M' * ρ * (deltaScaled + 1))) + |C₃| * (h * M' * ρ * (deltaScaled + 1)) + 2 * (h * M' * ρ * (deltaScaled + 1)) := by
    ring
  rw [hTotalCoeffEq]
  have p1 := mul_nonneg hAbsCNonneg hScaledNonneg
  have p2 := mul_nonneg (abs_nonneg C₃) hScaledNonneg
  linarith

end ZetaTheory.SieveParams.Sieve.ParameterRegime3.Base
