/- Reading edition
Shows that for Θ at least 100, r at most Θ, e equal to (T^ce)⁻¹ with ce at least 2, and T
at least Θ^c for c depending on A, the accumulated error terms are bounded by Θ to the
power -A. The archive name hThetaLeT states Θ^c ≤ T, not Θ ≤ T. The archive name lowDigitSum sc n is T raised to -(1/3)^n. No digits are summed.
-/

module
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.Full2.SaturationEstimates.RampProfileFacts

open ZeroEstimates

theorem error_terms_le_theta_pow (A : ℕ) : ∃ c : ℕ, ∀ (sc : InfiniteDepthScaling) (ce : ℕ), 2 ≤ ce → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
    Θ ^ (-((A + 1 : ℕ) : ℝ)) + ((10 * r : ℝ≥0) : ℝ) * (PrimePowerApproximation.lowDigitSum sc 4 * √((r + 1 : ℕ) : ℝ)) +
        ((r : ℝ≥0) : ℝ) * ((1 + ((10 : ℝ≥0) : ℝ)) * (10 * √(sc.e * sc.T * ((r + 1 : ℕ) : ℝ)))) ≤
      Θ ^ (-(A : ℝ)) := by
  refine ⟨81 * (A + 4), ?_⟩
  intro sc ce hce he Θ r hRLeTheta hΘ hThetaLeT
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast]
  have hy1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) = (Θ ^ (A + 1))⁻¹ := by rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast]
  have hc1 : ((10 * r : ℝ≥0) : ℝ) = 10 * r := by push_cast; ring
  have hRCastNNReal : ((r : ℝ≥0) : ℝ) = r := by simp
  have hc3 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  have hRSuccCast : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
  rw [hy, hy1, hc1, hRCastNNReal, hc3, hRSuccCast]
  set Q := (Θ ^ A)⁻¹ with hQ
  have hQPos : 0 < Q := inv_pos.2 (pow_pos hThetaPos A)
  have hThetaPowFourPos : (0 : ℝ) < Θ ^ 4 := pow_pos hThetaPos 4
  set u := (Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hThetaPowFourPos
  have hThetaSqMulUBound : Θ * Θ * u ≤ 1 / 10000 := by
    have h4 : Θ * Θ * u = (Θ ^ 2)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have hThetaUSmall : Θ * u ≤ 1 / 1000000 := by
    have h4 : Θ * u = (Θ ^ 3)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (1000000 : ℝ) ≤ Θ ^ 3 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have t1 : (Θ ^ (A + 1))⁻¹ ≤ Q / 100 := by
    rw [pow_succ, mul_inv, hQ]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hThetaPos (by norm_num)]; simpa using hΘ
    have hQ' := hQPos.le
    rw [hQ] at hQ'
    nlinarith
  have hDigitFourLeQMulU : PrimePowerApproximation.lowDigitSum sc 4 ≤ Q * u := by
    have hThetaPowLeT : Θ ^ (81 * (A + 4)) ≤ sc.T := hThetaLeT
    unfold PrimePowerApproximation.lowDigitSum
    have hNegThirdPowFourEq : -((1 / 3 : ℝ) ^ 4) = -(1 / 81 : ℝ) := by norm_num
    rw [hNegThirdPowFourEq]
    calc sc.T ^ (-(1 / 81 : ℝ)) ≤ (Θ ^ (81 * (A + 4))) ^ (-(1 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hThetaPos _) hThetaPowLeT (by norm_num)
      _ = (Θ ^ (A + 4))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le, ← Real.rpow_natCast, ← Real.rpow_neg hThetaPos.le]
          congr 1
          push_cast
          ring
      _ = Q * u := by rw [pow_add, mul_inv]
  have hLowFourNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := Real.rpow_nonneg hTPos.le _
  have hSqrtRSuccLeTheta : √((r : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left hThetaPos.le]
    nlinarith
  have hs1 : 0 ≤ √((r : ℝ) + 1) := Real.sqrt_nonneg _
  have t2 : 10 * (r : ℝ) * (PrimePowerApproximation.lowDigitSum sc 4 * √((r : ℝ) + 1)) ≤ Q / 1000 := by
    have h := mul_le_mul hDigitFourLeQMulU hSqrtRSuccLeTheta hs1 (mul_nonneg hQPos.le hu0.le)
    have h' : 10 * (r : ℝ) * (PrimePowerApproximation.lowDigitSum sc 4 * √((r : ℝ) + 1)) ≤ 10 * Θ * (Q * u * Θ) :=
      mul_le_mul (by linarith) h (mul_nonneg hLowFourNonneg hs1) (by linarith)
    have h'' : 10 * Θ * (Q * u * Θ) = 10 * Q * (Θ * Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left hThetaSqMulUBound (by linarith : (0 : ℝ) ≤ 10 * Q)
    linarith
  have hETLeInvT : sc.e * sc.T ≤ sc.T⁻¹ := by
    have h2 : sc.T ^ 2 ≤ sc.T ^ ce := pow_le_pow_right₀ hOneLeT hce
    rw [he, inv_mul_le_iff₀ (pow_pos hTPos ce)]
    calc sc.T = sc.T ^ 2 * sc.T⁻¹ := by rw [sq, mul_assoc, mul_inv_cancel₀ hTPos.ne', mul_one]
      _ ≤ sc.T ^ ce * sc.T⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hTPos.le)
  have hInvTLeInvThetaPow : sc.T⁻¹ ≤ (Θ ^ (2 * A + 10))⁻¹ := by
    have h1 : Θ ^ (2 * A + 10) ≤ Θ ^ (81 * (A + 4)) := pow_le_pow_right₀ hOneLeTheta (by omega)
    exact inv_anti₀ (pow_pos hThetaPos _) (h1.trans hThetaLeT)
  have hSqrtETRSuccLeQMulU : √(sc.e * sc.T * ((r : ℝ) + 1)) ≤ Q * u := by
    rw [Real.sqrt_le_left (mul_nonneg hQPos.le hu0.le)]
    have hRSuccLeThetaSq : (r : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
    have hETNonneg : 0 ≤ sc.e * sc.T := mul_nonneg sc.tPowInvPos.le hTPos.le
    calc sc.e * sc.T * ((r : ℝ) + 1) ≤ (Θ ^ (2 * A + 10))⁻¹ * Θ ^ 2 :=
          mul_le_mul (hETLeInvT.trans hInvTLeInvThetaPow) hRSuccLeThetaSq (by linarith) (inv_nonneg.2 (pow_pos hThetaPos _).le)
      _ = (Q * u) ^ 2 := by
          rw [hQ, hu]
          field_simp
          ring
  have hScaledRootLeQDivThousand : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Q / 1000 := by
    have hs0 : 0 ≤ √(sc.e * sc.T * ((r : ℝ) + 1)) := Real.sqrt_nonneg _
    have h' : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Θ * (110 * (Q * u)) := by
      have := mul_le_mul_of_nonneg_left hSqrtETRSuccLeQMulU (by norm_num : (0 : ℝ) ≤ 110)
      exact mul_le_mul hRLeTheta (by linarith) (by positivity) (by linarith)
    have h'' : Θ * (110 * (Q * u)) = 110 * Q * (Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left hThetaUSmall (by linarith : (0 : ℝ) ≤ 110 * Q)
    linarith
  linarith

end ZetaTheory.Full2.SaturationEstimates.RampProfileFacts
