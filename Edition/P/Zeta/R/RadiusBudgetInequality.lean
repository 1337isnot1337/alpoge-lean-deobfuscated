/- Reading edition
Proves an explicit real inequality showing that a^10·G plus a logarithmic correction
involving r+ρ stays below 2a^10·G when a ≥ 10^5 and G ≥ a^1000.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZetaTheory.GradedFlag.RadiusBudgetInequality

theorem radius_budget_le_double {a G r ρ : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hra : r + ρ ≤ a) :
    a ^ 10 * G + 20 * (r + ρ + 1) * a * (1 + Real.log (a / (2 * a ^ 10 * G)⁻¹)) + r + 1 ≤ 2 * a ^ 10 * G := by
  have hOneLeA : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith
  have hALeAPowThousand : a ≤ a ^ 1000 := le_self_pow₀ hOneLeA (by norm_num)
  have hOneLeG : 1 ≤ G := le_trans (le_trans hOneLeA hALeAPowThousand) hG
  have hGPos : 0 < G := by linarith
  have hAPowTwentyPos : (0 : ℝ) < a ^ 20 := by positivity
  have hLogRatioEq : Real.log (a / (2 * a ^ 10 * G)⁻¹) = Real.log 2 + 11 * Real.log a + Real.log G := by
    rw [div_inv_eq_mul]
    have e : a * (2 * a ^ 10 * G) = 2 * a ^ 11 * G := by ring
    rw [e, Real.log_mul (by positivity) hGPos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hla : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have hLogANonneg : 0 ≤ Real.log a := Real.log_nonneg hOneLeA
  have hLogGUpper : Real.log G ≤ G / a ^ 20 + 20 * a := by
    have e : Real.log G = Real.log (G / a ^ 20) + 20 * Real.log a := by
      rw [Real.log_div hGPos.ne' hAPowTwentyPos.ne', Real.log_pow]
      push_cast
      ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos hGPos hAPowTwentyPos)
    rw [e]
    linarith
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hOneLeG
  set L := 1 + Real.log (a / (2 * a ^ 10 * G)⁻¹) with hL
  have hLNonneg : 0 ≤ L := by
    rw [hL, hLogRatioEq]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hLUpper : L ≤ 2 + 31 * a + G / a ^ 20 := by
    rw [hL, hLogRatioEq]
    linarith
  have hK : 20 * (r + ρ + 1) * a ≤ 40 * a ^ 2 := by nlinarith
  have s1 : 20 * (r + ρ + 1) * a * L ≤ 40 * a ^ 2 * L := mul_le_mul_of_nonneg_right hK hLNonneg
  have s2 : 40 * a ^ 2 * L ≤ 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) :=
    mul_le_mul_of_nonneg_left hLUpper (by positivity)
  have hScaledGDivPowLeG : 40 * a ^ 2 * (G / a ^ 20) ≤ G := by
    have e : 40 * a ^ 2 * (G / a ^ 20) = (40 / a ^ 18) * G := by
      field_simp
    rw [e]
    have hFortyLeAPowEighteen : 40 ≤ a ^ 18 := le_trans (by linarith) (le_self_pow₀ hOneLeA (by norm_num))
    have hq : 40 / a ^ 18 ≤ 1 := (div_le_one (by positivity)).2 hFortyLeAPowEighteen
    exact mul_le_of_le_one_left hGPos.le hq
  have hCubicSumLeAPowFour : 40 * a ^ 2 * (2 + 31 * a) + a + 1 ≤ a ^ 4 := by
    have h3 : 0 ≤ a ^ 3 := by positivity
    have hAPowFourEqMulCube : a ^ 4 = a * a ^ 3 := by ring
    have hALeACube : a ≤ a ^ 3 := le_self_pow₀ hOneLeA (by norm_num)
    have hASqLeACube : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ hOneLeA (by norm_num)
    have hConstCubeLe : 1322 * a ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  have hAPowFourLeG : a ^ 4 ≤ G := le_trans (pow_le_pow_right₀ hOneLeA (by norm_num)) hG
  have hTwoGLeAPowTenG : 2 * G ≤ a ^ 10 * G := by
    have : (2 : ℝ) ≤ a ^ 10 := le_trans (by linarith) (le_self_pow₀ hOneLeA (by norm_num))
    exact mul_le_mul_of_nonneg_right this hGPos.le
  have e2 : 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) = 40 * a ^ 2 * (2 + 31 * a) + 40 * a ^ 2 * (G / a ^ 20) := by
    ring
  linarith

end ZetaTheory.GradedFlag.RadiusBudgetInequality
