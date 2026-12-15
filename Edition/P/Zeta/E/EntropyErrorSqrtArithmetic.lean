/- Reading edition
Real arithmetic lemma converting an entropy bound built from probabilities 1/D and T⁻⁸
into 2√h ≤ √M(4√(10 log D / D) + 4/T).
-/

module
public import P.Zeta.S.ShearCarryIndicators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem two_sqrt_entropy_bound_le {P M denominator3 T h : ℝ} (hIndexJ : 2 ≤ denominator3) (hT : 100 ≤ T) (hP0 : 0 ≤ P) (hPLeM : P ≤ M)
    (hh : h ≤ P * ((1 / denominator3) * Real.log (1 / (1 / denominator3)) + 2 * (1 / denominator3) +
      ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹))) :
    2 * √h ≤ √M * (4 * √(10 * Real.log denominator3 / denominator3) + 4 / T) := by
  have hLogArgPos : 0 < denominator3 := by linarith
  have hTPos : 0 < T := by linarith
  have hLogTwoLe : Real.log 2 ≤ Real.log denominator3 := Real.log_le_log (by norm_num) hIndexJ
  have hLogTwoLower := Real.log_two_gt_d9
  have hx0 : 0 ≤ 10 * Real.log denominator3 / denominator3 := div_nonneg (by linarith) hLogArgPos.le
  have ha : (1 / denominator3) * Real.log (1 / (1 / denominator3)) + 2 * (1 / denominator3) ≤ 10 * Real.log denominator3 / denominator3 := by
    rw [one_div_one_div]
    have e : (1 / denominator3) * Real.log denominator3 + 2 * (1 / denominator3) = (Real.log denominator3 + 2) / denominator3 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hLogArgPos.le
  have hb : (T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹ ≤ (1 / T) ^ 2 := by
    have hLogInvPowEight : Real.log (1 / (T ^ 8)⁻¹) = 8 * Real.log T := by
      rw [one_div, inv_inv, Real.log_pow]; norm_num
    have hLogTLeT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hTPos).trans (by linarith)
    have h5 : (100 : ℝ) ≤ T ^ 5 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    have hHundredTLeSixth : 100 * T ≤ T ^ 6 := by
      have hSixthEqMulFifth : T ^ 6 = T * T ^ 5 := by ring
      rw [hSixthEqMulFifth]; nlinarith
    have hs0 : 0 ≤ (T ^ 8)⁻¹ := by positivity
    have hy : (1 / T) ^ 2 = (T ^ 8)⁻¹ * T ^ 6 := by
      have hT' : T ≠ 0 := hTPos.ne'
      field_simp
    rw [hLogInvPowEight, hy]
    have hk : 8 * Real.log T + 2 ≤ T ^ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hs0]
  set x := √(10 * Real.log denominator3 / denominator3) with hxDef
  have hxx : x ^ 2 = 10 * Real.log denominator3 / denominator3 := Real.sq_sqrt hx0
  have hXNonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ 1 / T := by positivity
  have hSumSqNonneg : 0 ≤ x ^ 2 + (1 / T) ^ 2 := by positivity
  have hMNonneg : 0 ≤ M := hP0.trans hPLeM
  have hab : h ≤ M * (x ^ 2 + (1 / T) ^ 2) := by
    have hsum : (1 / denominator3) * Real.log (1 / (1 / denominator3)) + 2 * (1 / denominator3) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) ≤ x ^ 2 + (1 / T) ^ 2 := by
      rw [hxx]; linarith
    calc h ≤ _ := hh
      _ ≤ P * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_left hsum hP0
      _ ≤ M * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_right hPLeM hSumSqNonneg
  have hsq : √h ≤ √M * (x + 1 / T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ x + 1 / T), ← Real.sqrt_mul hMNonneg]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg hMNonneg (mul_nonneg hXNonneg hy0)]
  have hSqrtMNonneg : 0 ≤ √M := Real.sqrt_nonneg _
  have hFourDivT : 4 / T = 4 * (1 / T) := by ring
  rw [hFourDivT]
  nlinarith [mul_nonneg hSqrtMNonneg hXNonneg, mul_nonneg hSqrtMNonneg hy0]

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry
