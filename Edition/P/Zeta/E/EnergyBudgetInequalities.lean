/- Reading edition
Proves two real inequalities controlling an energy budget, one bounding the total by
hT²/10⁹ and one rearranging it into a decrease plus a term of order hKN(n² + εn E²).
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.EnergyBudget

theorem energy_budget_le {N h D Θ K n firstFactor hLogRatioLe6 ε η S A b T q : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hDLe10 : D ≤ h * Θ)
    (hOneLeTheta6 : 1 ≤ Θ) (hK0 : 0 ≤ K) (hK : 2 * K ≤ Θ) (hnNonneg : 0 ≤ n) (hNLeTheta3 : n ≤ Θ) (hS0 : 0 ≤ S)
    (hE : 100 ≤ firstFactor * hLogRatioLe6) (hProductLeTheta : firstFactor * hLogRatioLe6 ≤ Θ) (hε0 : 0 ≤ ε) (hkAux4 : ε ≤ 1 / 2) (hEtaNonneg5 : 0 ≤ η) (hEtaLe : η ≤ 1 / 10000)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (hNThetaPowLeQPow : N * Θ ^ 4 ≤ q ^ 51)
    (hT : 10 ^ 11 * q ^ 51 ≤ T ^ 2) :
    (N * D + h) - N * (h * S * (firstFactor * hLogRatioLe6 - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (firstFactor * hLogRatioLe6) ^ 2 + 10 / (firstFactor * hLogRatioLe6)) ≤ h * T ^ 2 / 10 ^ 9 := by
  have hNPos7 : 0 ≤ N := by linarith
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hProductNonneg : 0 ≤ firstFactor * hLogRatioLe6 := by linarith
  have hNhNonneg : 0 ≤ N * h := mul_nonneg hNPos7 hh.le
  have hBounds2 : 20 * (ε + η) * n * (firstFactor * hLogRatioLe6) ^ 2 + 10 / (firstFactor * hLogRatioLe6) ≤ 41 * Θ ^ 3 := by
    have hNProductSqLeThetaCube : n * (firstFactor * hLogRatioLe6) ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul hNLeTheta3 (pow_le_pow_left₀ hProductNonneg hProductLeTheta 2) (sq_nonneg _) hThetaNonneg
    have hErrorFactorLe : (ε + η) * (n * (firstFactor * hLogRatioLe6) ^ 2) ≤ n * (firstFactor * hLogRatioLe6) ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg hnNonneg (sq_nonneg _)) (by linarith)
    have hPowerLowerBound : 10 / (firstFactor * hLogRatioLe6) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Θ ≤ Θ ^ 3 := by simpa using pow_le_pow_right₀ hOneLeTheta6 (show 1 ≤ 3 by norm_num)
    linarith
  have hErrorSumNonneg : 0 ≤ 20 * (ε + η) * n * (firstFactor * hLogRatioLe6) ^ 2 + 10 / (firstFactor * hLogRatioLe6) :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) hnNonneg) (sq_nonneg _)) (div_nonneg (by norm_num) hProductNonneg)
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (firstFactor * hLogRatioLe6) ^ 2 + 10 / (firstFactor * hLogRatioLe6)) ≤ (Θ * N * h) * (41 * Θ ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hNPos7) hh.le) hBounds2 hErrorSumNonneg
      (mul_nonneg (mul_nonneg hThetaNonneg hNPos7) hh.le)
  have f1 : N * D ≤ N * h * Θ := by have := mul_le_mul_of_nonneg_left hDLe10 hNPos7; linarith
  have hKNonneg3 : K * n * n ≤ Θ * Θ * Θ :=
    mul_le_mul (mul_le_mul (by linarith) hNLeTheta3 hnNonneg hThetaNonneg) hNLeTheta3 hnNonneg (mul_nonneg hThetaNonneg hThetaNonneg)
  have hNhKnnLeNhThetaCube : N * h * (K * n * n) ≤ N * h * (Θ * Θ * Θ) := mul_le_mul_of_nonneg_left hKNonneg3 hNhNonneg
  have hNhThetaLeNhThetaFourth : N * h * Θ ≤ N * h * Θ ^ 4 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hOneLeTheta6 (show 1 ≤ 4 by norm_num)) hNhNonneg
  have hThetaCubeLeFourth : N * h * Θ ^ 3 ≤ N * h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeTheta6 (by norm_num)) hNhNonneg
  have hHLeNhThetaFourth : h ≤ N * h * Θ ^ 4 := by
    have : (1 : ℝ) ≤ N * Θ ^ 4 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hOneLeTheta6)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have hScaledThetaLeQPow : h * (N * Θ ^ 4) ≤ h * q ^ 51 := mul_le_mul_of_nonneg_left hNThetaPowLeQPow hh.le
  have hScaledQPowLeHTSq : h * (10 ^ 11 * q ^ 51) ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left hT hh.le
  have hHQPowNonneg : 0 ≤ h * q ^ 51 := le_trans (mul_nonneg hh.le (mul_nonneg hNPos7 (pow_nonneg hThetaNonneg _))) hScaledThetaLeQPow
  have hSE : 0 ≤ N * h * S * (firstFactor * hLogRatioLe6) := mul_nonneg (mul_nonneg hNhNonneg hS0) hProductNonneg
  linarith

theorem energy_budget_rearrange {N h D K n firstFactor hLogRatioLe6 ε η S A b T scaleFactor14 : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hE : 100 ≤ firstFactor * hLogRatioLe6) (hEtaProductSqLeOne : η * (firstFactor * hLogRatioLe6) ^ 2 ≤ 1)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (hScaledFactorLeH : T ^ 6 * scaleFactor14 ≤ h) :
    (N * D + h) - N * (h * S * (firstFactor * hLogRatioLe6 - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (firstFactor * hLogRatioLe6) ^ 2 + 10 / (firstFactor * hLogRatioLe6)) + T ^ 6 * scaleFactor14 ≤
      N * (D - h * S * firstFactor * hLogRatioLe6) + 1000 * h * K * N * (n ^ 2 + ε * n * (firstFactor * hLogRatioLe6) ^ 2) := by
  have hNPos7 : 0 ≤ N := by linarith
  have hnNonneg : 0 ≤ n := by linarith
  have hKNhNonneg : 0 ≤ K * N * h := mul_nonneg (mul_nonneg (by linarith) hNPos7) hh.le
  have hBounds2 : 20 * (ε + η) * n * (firstFactor * hLogRatioLe6) ^ 2 + 10 / (firstFactor * hLogRatioLe6) ≤ 20 * ε * n * (firstFactor * hLogRatioLe6) ^ 2 + 20 * n + 1 / 10 := by
    have h1 : η * (firstFactor * hLogRatioLe6) ^ 2 * n ≤ n := mul_le_of_le_one_left hnNonneg hEtaProductSqLeOne
    have hPowerLowerBound : 10 / (firstFactor * hLogRatioLe6) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (firstFactor * hLogRatioLe6) ^ 2 + 10 / (firstFactor * hLogRatioLe6)) ≤
      (K + K) * N * h * (20 * ε * n * (firstFactor * hLogRatioLe6) ^ 2 + 20 * n + 1 / 10) :=
    mul_le_mul_of_nonneg_left hBounds2 (mul_nonneg (mul_nonneg (by linarith) hNPos7) hh.le)
  have hScaledErrorNonneg : 0 ≤ K * N * h * (ε * n * (firstFactor * hLogRatioLe6) ^ 2) := mul_nonneg hKNhNonneg (mul_nonneg (mul_nonneg hε0 hnNonneg) (sq_nonneg _))
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hOneLeNSq : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have hKNhNLeKNhNSq : K * N * h * n ≤ K * N * h * n ^ 2 := mul_le_mul_of_nonneg_left hn2 hKNhNonneg
  have hKNhLeKNhNSq : K * N * h ≤ K * N * h * n ^ 2 := le_mul_of_one_le_right hKNhNonneg hOneLeNSq
  have hHLeKNhNSq : h ≤ K * N * h * n ^ 2 := by
    have : (1 : ℝ) ≤ K * N * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hN1) hOneLeNSq
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have hKNonneg3 : N * h * ((K * n) * (5 * n)) = 5 * (K * N * h * n ^ 2) := by ring
  linarith

end ZetaTheory.SieveParams.Sieve.EnergyBudget
