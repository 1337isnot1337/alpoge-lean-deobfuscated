/- Reading edition
Bounds two logarithmic expressions involving the radius by one quarter of the same
quantity under growth and scale assumptions.
-/

module

public import P.Zeta.Q.QuadraticGapAndRootEstimates

@[expose] public section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.SplitSlopeEstimates

theorem log_radius_errors_le_quarter {k : ℕ} (hk : 1 ≤ k) {c thetaExp : ℕ} {C R₀ t s Θ M a H T : ℝ} (ht : 0 < t) (hTEqSq : t = s ^ 2)
    (hs1 : 1 ≤ s) (hKLeS : (k : ℝ) ≤ s) (hHundredLe8 : 100 ≤ Θ) (hM1 : 1 ≤ M) (hCLe16 : C ≤ Θ ^ thetaExp)
    (hSecondLe2 : 10 ^ 8 * Θ ^ (thetaExp + 3) ≤ Θ ^ c) (hFirstLe2 : 10 ^ 8 * Θ ^ (thetaExp + 5) ≤ Θ ^ c) (hkLeT : (k : ℝ) ≤ T)
    (hLogTNonneg4 : Real.log T ≤ Θ) (hρ : R₀ ≤ 207 * Θ ^ 2 * Real.sqrt M * t) (hR1 : 1 ≤ R₀) (hOneLeA3 : 1 ≤ a)
    (hALeTwo2 : a ≤ 2) (hOneLeH : 1 ≤ H) (hLogLe40 : Real.log (2 * H) ≤ 2 * Θ)
    (hKLe16 : k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t) :
    C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤ k * t * (M * Θ ^ c * t) / 4 ∧
      C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤ k * t * (M * Θ ^ c * t) / 4 := by
  have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hMNonneg : (0 : ℝ) ≤ M := by linarith
  have hSqrtMNonneg := Real.sqrt_nonneg M
  have hSqrtMMulSelf : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMNonneg
  have hSqrtMLeM : Real.sqrt M ≤ M := sqrt_le_self_of_one_le3 hM1
  have hThetaPowNonneg : 0 ≤ Θ ^ thetaExp := pow_nonneg hThetaPos.le _
  have hKMTSqNonneg : 0 ≤ (k : ℝ) * M * t ^ 2 := by positivity
  have hRadiusBoundNonneg : 0 ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by positivity
  have hProductRearrange : (k : ℝ) * t * (M * Θ ^ c * t) / 4 = Θ ^ c * (k * M * t ^ 2) / 4 := by ring
  constructor
  · have hLogExpMulKNonneg : 0 ≤ Real.log (Real.exp 1 * k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hlk : Real.log (Real.exp 1 * k) ≤ 2 * Θ := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt (by linarith)), Real.log_exp]
      have := Real.log_le_log (by linarith) hkLeT
      linarith
    have hy0 : 0 ≤ (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hLogExpMulKNonneg
    have hy : (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤
        k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ) := by
      have one_le_I_two : (2 * R₀) ^ 2 ≤ (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have alpha_add_three_le_two_pow_I_two := mul_le_mul one_le_I_two hlk hLogExpMulKNonneg (sq_nonneg _)
      have hMulLe48 := mul_le_mul_of_nonneg_left alpha_add_three_le_two_pow_I_two (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hC := mul_le_mul hCLe16 hy hy0 hThetaPowNonneg
    have hThetaProductEq : Θ ^ thetaExp * ((k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ)) =
        342792 * Θ ^ (thetaExp + 5) * (k * M * t ^ 2) := by
      calc _ = 342792 * (Θ ^ thetaExp * Θ ^ 5) * (k * (Real.sqrt M * Real.sqrt M) * t ^ 2) := by ring
        _ = _ := by rw [hSqrtMMulSelf, ← pow_add]
    have hMulKMTSqLe2 := mul_le_mul_of_nonneg_right hFirstLe2 hKMTSqNonneg
    have hThetaPowKMTSqNonneg := mul_nonneg (pow_nonneg hThetaPos.le (thetaExp + 5)) hKMTSqNonneg
    have hRegroup : C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) =
        C * ((k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k)) := by ring
    rw [hRegroup, hProductRearrange]
    linarith only [hC, hThetaProductEq, hMulKMTSqLe2, hThetaPowKMTSqNonneg]
  · have hOneLeTwoAH : (1 : ℝ) ≤ 2 * a * H := by nlinarith
    have hOneLeKTwoR : (1 : ℝ) ≤ k * (2 * R₀) := by nlinarith
    have hLogProductEqSum : Real.log (2 * a * H * k * (2 * R₀)) = Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      rw [show (2 : ℝ) * a * H * k * (2 * R₀) = (2 * a * H) * (k * (2 * R₀)) by ring,
        Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hLogTwoAHLe : Real.log (2 * a * H) ≤ 3 * Θ := by
      have e1 : Real.log (2 * a * H) ≤ Real.log (2 * (2 * H)) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_mul (x := 2) (y := 2 * H)  (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have hKTwoRLeTSq : (k : ℝ) * (2 * R₀) ≤ t ^ 2 := by
      have one_le_I_two : (k : ℝ) * (2 * R₀) ≤ k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have hMulLe48 := mul_le_mul_of_nonneg_right hKLe16 ht.le
      have e : (k : ℝ) * (2 * (207 * Θ ^ 2 *  Real.sqrt M * t)) = k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) * t := by
        ring
      have e2 : t * t = t ^ 2 := by ring
      linarith
    have hlt : Real.log (k * (2 * R₀)) ≤ 4 *  s := by
      have e1 : Real.log (k * (2 * R₀)) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) hKTwoRLeTSq
      have e2 : Real.log (t ^ 2) = 4 * Real.log s := by
        rw [hTEqSq, ← pow_mul, Real.log_pow]
        norm_num
      have hLogSLeSubOne : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hLogSumNonneg : 0 ≤ Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      have := Real.log_nonneg hOneLeTwoAH
      have := Real.log_nonneg hOneLeKTwoR
      linarith
    have hc1 : 0 ≤ (k : ℝ) ^ 2 * (2 * (207 *  Θ ^ 2 * Real.sqrt M * t)) := by positivity
    have hy0 : 0 ≤ (k : ℝ) ^ 2 * (2 * R₀) *   Real.log (2 * a * H * k * (2 * R₀)) := by
      rw [hLogProductEqSum]
      exact mul_nonneg (by positivity) hLogSumNonneg
    have hy : (k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤
        k ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s) := by
      rw [hLogProductEqSum]
      have one_le_I_two : Real.log (2 * a * H) + Real.log (k * (2 * R₀)) ≤ 3 * Θ + 4 * s := by linarith
      have alpha_add_three_le_two_pow_I_two := mul_le_mul (mul_le_mul_of_nonneg_left
        (show 2 * R₀ ≤ 2 * (207 * Θ ^ 2 * Real.sqrt M * t) by linarith) (sq_nonneg (k : ℝ))) one_le_I_two hLogSumNonneg hc1
      linarith
    have hC := mul_le_mul hCLe16 hy hy0 hThetaPowNonneg
    have hMulLe48 : 3 * Θ + 4 * s ≤ 7 * Θ * s := by nlinarith
    have hProductLe := mul_le_mul hKLeS hSqrtMLeM hSqrtMNonneg (by linarith)
    have c1 : 0 ≤ Θ ^ thetaExp * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) := mul_nonneg hThetaPowNonneg hc1
    have hScaledProductLe := mul_le_mul_of_nonneg_left hMulLe48 c1
    have e1 : Θ ^ thetaExp * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (7 * Θ * s) =
        2898 * Θ ^ (thetaExp + 3) * (k * t * s) * (k * Real.sqrt M) := by ring
    have c2 : 0 ≤ 2898 * Θ ^ (thetaExp + 3) * ((k : ℝ) * t * s) := by
      have := pow_nonneg hThetaPos.le (thetaExp + 3)
      have : 0 ≤ (k : ℝ) * t * s := by positivity
      positivity
    have hScaledSMLe := mul_le_mul_of_nonneg_left hProductLe c2
    have e2 : 2898 * Θ ^ (thetaExp + 3) * ((k : ℝ) * t * s) * (s * M) = 2898 * Θ ^ (thetaExp + 3) * (k * M * t ^ 2) := by
      rw [show t ^ 2 = t * s ^ 2 by rw [← hTEqSq]; ring]
      ring
    have hMulKMTSqLe := mul_le_mul_of_nonneg_right hSecondLe2 hKMTSqNonneg
    have hn3 := mul_nonneg (pow_nonneg hThetaPos.le (thetaExp + 3)) hKMTSqNonneg
    have hRegroup : C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) =
        C * ((k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀))) := by ring
    have hThetaProductEq2 : Θ ^ thetaExp * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s)) =
        Θ ^ thetaExp * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (3 * Θ + 4 * s) := by ring
    rw [hRegroup, hProductRearrange]
    linarith only [hC, hThetaProductEq2, hScaledProductLe, e1, hScaledSMLe, e2, hMulKMTSqLe, hn3]

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.SplitSlopeEstimates
