/- Reading edition
Combines bounds on weights, exponents and error terms to prove that the final aggregated
defect plus error budget is at most hΘ³⁵⁰ along with an intermediate explicit estimate.
-/

module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.SegmentReindex

theorem final_defect_le_theta_pow_350 {h n r eA e' H M₀ N₃ W totalWeight totalWeight4 E₁ D ε₁ C₂ Θ : ℝ}
    (hh : 1 ≤ h) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hE : 0 ≤ E₁) (hN₃ : 1 ≤ N₃) (hMOne4 : 1 ≤ M₀) (hH : 1 ≤ H)
    (hC : 0 ≤ C₂) (hELower4 : eA - n ≤ e') (hEPrimeLe : e' ≤ eA) (he0 : 0 ≤ e') (hε : 0 ≤ ε₁)
    (hEpsLe11 : ε₁ * n * (eA * Real.log 2) ^ 2 ≤ n ^ 2)
    (hD : D ≤ h * W * (eA * Real.log 2) + h * M₀ * E₁) (hW : H * W ≤ totalWeight + r * M₀) (hExponentBound8 : r * eA ≤ H)
    (hWeightSumNonneg2 : 0 ≤ totalWeight) (hWr : totalWeight ≤ r * (H * M₀)) (hWeightLe11 : totalWeight4 ≤ e' * totalWeight)
    (hΘ : 100 ≤ Θ) (hDLe19 : D ≤ h * Θ) (hHLeTheta : H ≤ Θ) (hMLe16 : M₀ ≤ Θ) (hNLePow2 : N₃ ≤ Θ ^ 301) (hNLe22 : n ≤ Θ)
    (hCLe19 : C₂ ≤ Θ) :
    N₃ * (H * (D + h) - h * (e' * totalWeight - totalWeight4) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤
        N₃ * (h * totalWeight4 * Real.log 2 + h * (H * M₀) * (E₁ + (3 + 2 * C₂) * n ^ 2)) ∧
      N₃ * (H * (D + h) - h * (e' * totalWeight - totalWeight4) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤ h * Θ ^ 350 := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set L2 := Real.log 2 with hL2
  have hHNonneg : 0 ≤ H := by linarith
  have hNThreeNonneg : 0 ≤ N₃ := by linarith
  have hMZeroNonneg : 0 ≤ M₀ := by linarith
  have hhNonneg : 0 ≤ h := by linarith
  have hnNonneg : 0 ≤ n := by linarith
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have heANonneg : 0 ≤ eA := le_trans he0 hEPrimeLe
  have hHMZeroNonneg : 0 ≤ H * M₀ := mul_nonneg hHNonneg hMZeroNonneg
  have hhLTwoNonneg : 0 ≤ h * L2 := mul_nonneg hhNonneg hLogTwoPos.le
  have hn2 : 4 ≤ n ^ 2 := by nlinarith only [hn]
  have hq : ε₁ * n * (e' * L2) ^ 2 ≤ n ^ 2 := by
    have h1 : (e' * L2) ^ 2 ≤ (eA * L2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg he0 hLogTwoPos.le) (mul_le_mul_of_nonneg_right hEPrimeLe hLogTwoPos.le) 2
    exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hε hnNonneg)) hEpsLe11
  have hProdCoeffNonneg : 0 ≤ C₂ * h * (H * M₀) * N₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hhNonneg) hHMZeroNonneg) hNThreeNonneg
  have f1 : C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * L2) ^ 2) ≤
      C₂ * h * (H * M₀) * N₃ * (2 * n ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq]) hProdCoeffNonneg
  have a1 := mul_le_mul_of_nonneg_left hD hHNonneg
  have hMulWLe := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg hhNonneg heANonneg) hLogTwoPos.le)
  have c1 : totalWeight * (eA - e') ≤ totalWeight * n := mul_le_mul_of_nonneg_left (by linarith) hWeightSumNonneg2
  have c2 : totalWeight ≤ n * (H * M₀) := hWr.trans (mul_le_mul_of_nonneg_right hrn hHMZeroNonneg)
  have hMulNLe : totalWeight * n ≤ n * (H * M₀) * n := mul_le_mul_of_nonneg_right c2 hnNonneg
  have hC1ScaledLe := mul_le_mul_of_nonneg_left (c1.trans hMulNLe) hhLTwoNonneg
  have d1 := mul_le_mul_of_nonneg_left hExponentBound8 (mul_nonneg hhLTwoNonneg hMZeroNonneg)
  have hhHMZeroNSqNonneg : 0 ≤ h * (H * M₀) * n ^ 2 := mul_nonneg (mul_nonneg hhNonneg hHMZeroNonneg) (sq_nonneg n)
  have e1 := mul_le_mul_of_nonneg_right hLogTwoLtOne.le hhHMZeroNSqNonneg
  have e2 := mul_le_mul_of_nonneg_right (hLogTwoLtOne.le.trans (by linarith : (1 : ℝ) ≤ n ^ 2))
    (mul_nonneg hhNonneg hHMZeroNonneg)
  have hOneLeMZeroNSq : 1 ≤ M₀ * n ^ 2 := by nlinarith only [hMOne4, hn2]
  have hScaledHhLe := mul_le_mul_of_nonneg_left hOneLeMZeroNSq (mul_nonneg hHNonneg hhNonneg)
  have hX : H * (D + h) - h * (e' * totalWeight - totalWeight4) * L2 - h * totalWeight4 * L2 ≤
      h * (H * M₀) * E₁ + 3 * (h * (H * M₀) * n ^ 2) := by
    linarith only [a1, hMulWLe, hC1ScaledLe, d1, e1, e2, hScaledHhLe]
  have hX' := mul_le_mul_of_nonneg_left hX hNThreeNonneg
  refine ⟨by linarith only [hX', f1], ?_⟩
  have g1 : 0 ≤ h * (e' * totalWeight - totalWeight4) * L2 :=
    mul_nonneg (mul_nonneg hhNonneg (by linarith)) hLogTwoPos.le
  have hLeMulTheta : h ≤ h * Θ := le_mul_of_one_le_right hhNonneg hOneLeTheta
  have hDAddhLe : D + h ≤ 2 * h * Θ := by linarith only [hDLe19, hLeMulTheta]
  have hTwoMulThetaNonneg : 0 ≤ 2 * h * Θ := mul_nonneg (by linarith) hThetaNonneg
  have p1 : H * (D + h) ≤ Θ * (2 * h * Θ) :=
    (mul_le_mul_of_nonneg_left hDAddhLe hHNonneg).trans (mul_le_mul_of_nonneg_right hHLeTheta hTwoMulThetaNonneg)
  have p2 : N₃ * (H * (D + h) - h * (e' * totalWeight - totalWeight4) * L2) ≤ N₃ * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [p1, g1]) hNThreeNonneg
  have hNThreeMulLe : N₃ * (Θ * (2 * h * Θ)) ≤ Θ ^ 301 * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_right hNLePow2 (mul_nonneg hThetaNonneg hTwoMulThetaNonneg)
  have hCTwoHLe : C₂ * H ≤ Θ * Θ := mul_le_mul hCLe19 hHLeTheta hHNonneg hThetaNonneg
  have hCTwoHMZeroLe : C₂ * H * M₀ ≤ Θ * Θ * Θ := mul_le_mul hCTwoHLe hMLe16 hMZeroNonneg (mul_nonneg hThetaNonneg hThetaNonneg)
  have hCTwoHMZeroNThreeLe : C₂ * H * M₀ * N₃ ≤ Θ * Θ * Θ * Θ ^ 301 :=
    mul_le_mul hCTwoHMZeroLe hNLePow2 hNThreeNonneg (mul_nonneg (mul_nonneg hThetaNonneg hThetaNonneg) hThetaNonneg)
  have hnSqLeThetaSq : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hnNonneg hNLe22 2
  have hCTwoProdNSqLe : C₂ * H * M₀ * N₃ * n ^ 2 ≤ Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 :=
    mul_le_mul hCTwoHMZeroNThreeLe hnSqLeThetaSq (sq_nonneg n) (by positivity)
  have hScaledTwohLe := mul_le_mul_of_nonneg_left hCTwoProdNSqLe (by linarith : (0 : ℝ) ≤ 2 * h)
  have r1 : Θ ^ 303 ≤ Θ ^ 306 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hScaledR1Le := mul_le_mul_of_nonneg_left r1 hhNonneg
  have r2 : (4 : ℝ) ≤ Θ ^ 44 := le_trans (by linarith) (le_self_pow₀ hOneLeTheta (by norm_num))
  have hThetaPowSplit : Θ ^ 350 = Θ ^ 306 * Θ ^ 44 := by ring
  have hScaledR2Le := mul_le_mul_of_nonneg_left r2 (mul_nonneg hhNonneg (pow_nonneg hThetaNonneg 306))
  have s1 : Θ ^ 301 * (Θ * (2 * h * Θ)) = 2 * (h * Θ ^ 303) := by ring
  have s2 : Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 = Θ ^ 306 := by ring
  rw [s2] at hScaledTwohLe
  rw [s1] at hNThreeMulLe
  rw [hThetaPowSplit]
  linarith only [p2, hNThreeMulLe, f1, hScaledTwohLe, hScaledR1Le, hScaledR2Le]

end ZetaTheory.SieveParams.Sieve.SegmentReindex
