/- Reading edition
Proves that an explicit combination of the first and second digit-sum levels, square roots
and small powers of T is bounded by the fourth level.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.DiscriminantEstimates3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem approximationBound2 (sc : InfiniteDepthScaling) (hT : PrimePowerApproximation.isAdmissible2 sc) :
    2 * PrimePowerApproximation.lowDigitSum sc 2 + Real.sqrt (2 * (2 * sc.T ^ (1 / 18 : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 +
      sc.T ^ (1 / 900 : ℝ) / (2 * sc.T ^ (1 / 18 : ℝ)) +
      2 * PrimePowerApproximation.lowDigitSum sc 2 * (1 + sc.T ^ (1 / 18 : ℝ)) * Real.sqrt (sc.T ^ (1 / 900 : ℝ))) +
      2 * (2 * PrimePowerApproximation.lowDigitSum sc 2) * Real.sqrt (sc.T ^ (1 / 900 : ℝ))) ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
  have ht : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) ht
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) ht
  obtain ⟨s, hs⟩ : ∃ s, s = sc.T ^ (1 / 1800 : ℝ) := ⟨_, rfl⟩
  have hsk : ∀ k : ℕ, s ^ k = sc.T ^ ((k : ℝ) / 1800) := fun k => by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; congr 1; ring
  have hHundredLeS : 100 ≤ s := by
    have h1 : (100 : ℝ) ^ 1800 ≤ sc.T := by
      refine le_trans ?_ ht
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : ((100 : ℝ) ^ 1800) ^ (1 / 1800 : ℝ) = 100 := by
      rw [show (1 / 1800 : ℝ) = ((1800 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [hs, ← h3]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hΛ : sc.T ^ (1 / 18 : ℝ) = s ^ 100 := by rw [hsk]; norm_num
  have hH : sc.T ^ (1 / 900 : ℝ) = s ^ 2 := by rw [hsk]; norm_num
  have h1 : PrimePowerApproximation.lowDigitSum sc 1 = (s ^ 600)⁻¹ := by rw [hsk, PrimePowerApproximation.lowDigitSum, ← Real.rpow_neg hTPos.le]; norm_num
  have h2 : PrimePowerApproximation.lowDigitSum sc 2 = (s ^ 200)⁻¹ := by rw [hsk, PrimePowerApproximation.lowDigitSum, ← Real.rpow_neg hTPos.le]; norm_num
  have h4 : (s ^ 25)⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    rw [hsk, PrimePowerApproximation.lowDigitSum, ← Real.rpow_neg hTPos.le]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  rw [hΛ, hH, h1, h2, Real.sqrt_sq hs0.le]
  refine le_trans ?_ h4
  obtain ⟨w, hw⟩ : ∃ w, w = s⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 hs0
  have hw1 : w ≤ 1 / 100 := by rw [hw, one_div]; exact inv_anti₀ (by norm_num) hHundredLeS
  have hI : 2 * (2 * s ^ 100 * (s ^ 600)⁻¹ + s ^ 2 / (2 * s ^ 100) + 2 * (s ^ 200)⁻¹ * (1 + s ^ 100) * s) +
      2 * (2 * (s ^ 200)⁻¹) * s = 4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99 := by
    rw [hw]; field_simp; ring
  rw [hI, show (s ^ 200)⁻¹ = w ^ 200 by rw [hw, inv_pow], show (s ^ 25)⁻¹ = w ^ 25 by rw [hw, inv_pow]]
  have p : ∀ k : ℕ, 61 ≤ k → w ^ k ≤ w ^ 61 := fun k hk => pow_le_pow_of_le_one hw0.le (by linarith) hk
  have hWPowThirtyNonneg : 0 ≤ w ^ 30 := by positivity
  have hWPowTwentyFiveNonneg : 0 ≤ w ^ 25 := by positivity
  have hWPowThirtySqNonneg : 0 ≤ (w ^ 30) ^ 2 := by positivity
  have hPowSumLeWPowThirtySq : 4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99 ≤ (w ^ 30) ^ 2 := by
    have a1 := p 500 (by norm_num)
    have a2 := p 98 (by norm_num)
    have a3 := p 199 (by norm_num)
    have hPowNinetyNine := p 99 (by norm_num)
    have e : w ^ 61 = w * (w ^ 30) ^ 2 := by ring
    have m := mul_le_mul_of_nonneg_right hw1 hWPowThirtySqNonneg
    have hWPowNonneg : 0 ≤ w ^ 61 := by positivity
    linarith
  have hsq : Real.sqrt (4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99) ≤ w ^ 30 :=
    (Real.sqrt_le_sqrt hPowSumLeWPowThirtySq).trans_eq (Real.sqrt_sq hWPowThirtyNonneg)
  have hWPowTwoHundredLeThirtyOne : w ^ 200 ≤ w ^ 31 := pow_le_pow_of_le_one hw0.le (by linarith) (by norm_num)
  have hWPowThirtyLeTwentySix : w ^ 30 ≤ w ^ 26 := pow_le_pow_of_le_one hw0.le (by linarith) (by norm_num)
  have e1 : w ^ 31 = w * w ^ 30 := by ring
  have e2 : w ^ 26 = w * w ^ 25 := by ring
  have m1 := mul_le_mul_of_nonneg_right hw1 hWPowThirtyNonneg
  have hMulWPowTwentyFiveLe := mul_le_mul_of_nonneg_right hw1 hWPowTwentyFiveNonneg
  linarith

end ZetaTheory.Filter.DiscriminantEstimates3
